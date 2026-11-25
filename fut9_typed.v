(** * Futamura probe 9, part 1: typed optimisers.

    Barry (2026-11-23).  An optimiser [opt] (fut7_opt.v) is typed for an
    ontology [O] when, whenever [opt @ p ==> q], [p : Tp] and
    [Tp # U ==> Sm V], there is a type [Tq] with [q : Tq] and
    [Tq # U ==> Sm V] ([app_typed]).  Properties of [q] arise only when
    [Tp # U] has a value.  Since types are unique, one [Tq] serves every
    application ([app_typed_uniform]).  The type of [q] may differ from
    that of [p].

    This weakens option A ([typed_pres]), which also asked [q] to have a
    type whenever [p] has one ([typed_iff]).  The weakening matters only
    when [Tp] has no application: TMIX is not a rewrite in the sense of
    option A ([tmix_not_typed_rewrite]), but it is in the weak sense.

    Results:
    - [identity_typed_optimiser]: for every ontology;
    - [typed_optimiser_concrete]: what it gives for a concrete [p] (its
      type is itself); it does NOT fix [p];
    - [tmix_typed_optimiser]: an optimiser whose rewrites lie in TMIX is
      typed, for every ontology sound by values;
    - [mix_not_typed_optimiser]: mix is not a typed optimiser for
      paper_ontology;
    - [opt_fun_typed_optimiser], [optimisation_typed_optimiser]: probe 8's
      members of Optimisation that are optimisers are typed, with
      [Tq = Tp]. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates
  self_typing paper_ontology fun_ontology fut_mix fut_mix_sound3 fut_tmix fut2_check fut7_opt.
From BigStep Require Import fut8_crux fut8_ontology fut8_opt.
Set Default Proof Using "Type".

Local Notation PO := paper_ontology.
Local Notation OO := optim_ontology.
Ltac by_run9 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** ** Definitions *)

Section Defs.
Variable O : Combination.

(** Option A for one rewrite [p] to [q] (stronger; kept for comparison). *)
Definition typed_pres (p q : Combination) : Prop :=
  forall Tp, infer O @ p ==> Sm Tp ->
    exists Tq, infer O @ q ==> Sm Tq /\ (forall U V, tp O @ Tp @r U ==> Sm V -> tp O @ Tq @r U ==> Sm V).

(** The property of a typed rewrite: properties of [q] arise only when
    [Tp # U] has a value.  It is that of [tmix_head_types] ([Pm]). *)
Definition app_typed (p q : Combination) : Prop :=
  forall Tp U V, infer O @ p ==> Sm Tp -> tp O @ Tp @r U ==> Sm V ->
    exists Tq, infer O @ q ==> Sm Tq /\ tp O @ Tq @r U ==> Sm V.

Definition typed_optimiser (opt : Combination) : Prop :=
  optimiser opt /\ forall p q, opt @ p ==> q -> app_typed p q.

Definition typed_rewrite (R : Combination -> Combination -> Prop) : Prop :=
  forall p q, R p q -> same_apps p q /\ typed_pres p q.

Definition app_typed_rewrite (R : Combination -> Combination -> Prop) : Prop :=
  forall p q, R p q -> same_apps p q /\ app_typed p q.

Lemma infer_det : forall t T T', infer O @ t ==> Sm T -> infer O @ t ==> Sm T' -> T = T'.
Proof. intros t T T' H H'; pose proof (eval_deterministic _ _ H _ H') as E; inversion E; reflexivity. Qed.

(** Option A is the per-application property plus typability of [q]. *)
Theorem typed_iff : forall p q, typed_pres p q <->
  app_typed p q /\ (forall Tp, infer O @ p ==> Sm Tp -> exists Tq, infer O @ q ==> Sm Tq).
Proof.
  intros p q; split.
  - intro H; split.
    + intros Tp U V Hp HT; destruct (H Tp Hp) as [Tq [Hq HA]]; eauto.
    + intros Tp Hp; destruct (H Tp Hp) as [Tq [Hq _]]; eauto.
  - intros [HA HT] Tp Hp; destruct (HT Tp Hp) as [Tq Hq]; exists Tq; split; [exact Hq|].
    intros U V HU; destruct (HA Tp U V Hp HU) as [Tq' [Hq' HU']].
    rewrite (infer_det _ _ _ Hq Hq'); exact HU'.
Qed.

Corollary typed_pres_app_typed : forall p q, typed_pres p q -> app_typed p q.
Proof. intros p q H; apply typed_iff, H. Qed.

(** One [Tq] serves every application of [Tp]. *)
Theorem app_typed_uniform : forall p q, app_typed p q <->
  forall Tp, infer O @ p ==> Sm Tp -> (exists U V, tp O @ Tp @r U ==> Sm V) ->
    exists Tq, infer O @ q ==> Sm Tq /\ (forall U V, tp O @ Tp @r U ==> Sm V -> tp O @ Tq @r U ==> Sm V).
Proof.
  intros p q; split.
  - intros H Tp Hp [U [V HU]]; destruct (H Tp U V Hp HU) as [Tq [Hq _]].
    exists Tq; split; [exact Hq|]; intros U' V' HU'.
    destruct (H Tp U' V' Hp HU') as [Tq' [Hq' HA]]; rewrite (infer_det _ _ _ Hq Hq'); exact HA.
  - intros H Tp U V Hp HU; destruct (H Tp Hp (ex_intro _ U (ex_intro _ V HU))) as [Tq [Hq HA]]; eauto.
Qed.

(** ** The identity *)

Theorem identity_typed_optimiser : typed_optimiser 'I.
Proof.
  split; [exact identity_optimiser|].
  intros p q H; apply typed_pres_app_typed; intros Tp Hp; pose proof (eval_deterministic _ _ H _ (I_eval p)) as ->; eauto.
Qed.

(** ** Concrete arguments

    A concrete [p] is its own type, so when [p] has a type application,
    [q] must have a type with every type application of [p] itself.  It
    is not asked that [q = p]: contrast [update_fixes_concrete]
    (fut_mix.v) for Update. *)
Theorem typed_optimiser_concrete : forall opt p q, typed_optimiser opt ->
  concreteb p = true -> opt @ p ==> q -> (exists U V, tp O @ p @r U ==> Sm V) ->
  exists Tq, infer O @ q ==> Sm Tq /\ (forall U V, tp O @ p @r U ==> Sm V -> tp O @ Tq @r U ==> Sm V).
Proof.
  intros opt p q [_ H] Hc Hq Hex.
  exact (proj1 (app_typed_uniform p q) (H p q Hq) p (concrete_is_self_typed O p Hc) Hex).
Qed.

(** If [q] is also concrete, [Tq] is [q]. *)
Corollary typed_optimiser_concrete2 : forall opt p q, typed_optimiser opt ->
  concreteb p = true -> concreteb q = true -> opt @ p ==> q ->
  forall U V, tp O @ p @r U ==> Sm V -> tp O @ q @r U ==> Sm V.
Proof.
  intros opt p q Ho Hp Hq H U V HU.
  destruct (typed_optimiser_concrete opt p q Ho Hp H (ex_intro _ U (ex_intro _ V HU))) as [Tq [HTq HA]].
  rewrite (infer_det _ _ _ (concrete_is_self_typed O q Hq) HTq); exact (HA U V HU).
Qed.

(** ** TMIX *)

Hypothesis HO : ontology_sound O.

Theorem tmix_app_typed_rewrite : app_typed_rewrite (TMIX O).
Proof using HO.
  intros p q Hm; split; [exact (mix_ext _ _ (TMIX_MIX O _ _ Hm))|].
  intros Tp U V Hp HT; exact (tmix_head_types O HO p q Hm Tp U V Hp HT).
Qed.

(** An optimiser all of whose rewrites lie in TMIX is typed. *)
Corollary tmix_typed_optimiser : forall opt, (forall p q, opt @ p ==> q -> TMIX O p q) ->
  typed_optimiser opt.
Proof using HO.
  intros opt H; split.
  - intros p q u v Hq; exact (proj1 (tmix_app_typed_rewrite p q (H p q Hq)) u v).
  - intros p q Hq; exact (proj2 (tmix_app_typed_rewrite p q (H p q Hq))).
Qed.
End Defs.

(** ** TMIX is not a rewrite in the sense of option A

    [h = S2[K1 (Sm (Sm K)), K1 (K1 bool_nm)]] is concrete, so [h : h].
    Its static application [Sm (Sm K) @ K1 bool_nm] is the bare label
    [Bool], and TMIX rewrites [h] to [K1 Bool] (the side condition of
    [T_S] only constrains rebuilt forks).  [K1 Bool] has no type.  This
    does not contradict [tmix_head_types]: [h # U] fails for every [U],
    because [Sm (Sm K) # K1 bool_nm] would form the label [Bool]. *)
Definition h_lab : Combination := 'S2['K1 (Sm (Sm 'K)), 'K1 ('K1 bool_nm)].

Lemma h_lab_TMIX : forall O, TMIX O h_lab ('K1 Bool).
Proof.
  intros O; eapply T_S; [apply T_k1|apply T_k1| |].
  - apply TS_redex; [discriminate|unfold Bool; apply eval_to_fork].
  - intros _ E; discriminate E.
Qed.

Lemma K1_Bool_untyped : forall O T, ~ infer O @ ('K1 Bool) ==> Sm T.
Proof.
  intros O T H; apply infer_inv in H; inversion H as [ | | |u1 u2 U1 U2 Ht H1 H2 HL]; subst.
  exact (bare_label_untyped O bool_nm U2 H2).
Qed.

Lemma h_lab_no_app : forall O U V, ~ tp O @ h_lab @r U ==> Sm V.
Proof.
  intros O U V H; apply tp_inv in H; inversion H as [| | | |G H0 U0 V0 W R HL HG HH HR| | |]; subst.
  apply tp_inv in HG; inversion HG; subst. apply tp_inv in HH; inversion HH; subst.
  apply tp_inv in HR; inversion HR; subst.
  match goal with Hp : label_pair _ _ = false |- _ => cbn in Hp; discriminate Hp end.
Qed.

Theorem tmix_not_typed_rewrite : forall O,
  TMIX O h_lab ('K1 Bool) /\ infer O @ h_lab ==> Sm h_lab /\ (forall T, ~ infer O @ ('K1 Bool) ==> Sm T) /\
  (forall U V, ~ tp O @ h_lab @r U ==> Sm V) /\ ~ typed_rewrite O (TMIX O).
Proof.
  intros O; split; [apply h_lab_TMIX|split; [apply concrete_is_self_typed; vm_compute; reflexivity|]].
  split; [apply K1_Bool_untyped|split; [apply h_lab_no_app|]].
  intro H; destruct (proj2 (H _ _ (h_lab_TMIX O)) h_lab) as [Tq [Hq _]];
    [apply concrete_is_self_typed; vm_compute; reflexivity|exact (K1_Bool_untyped O Tq Hq)].
Qed.

(** ** mix is not a typed optimiser for paper_ontology

    [ex_branch = triage[Lf, S2[K1 (Sm (Sm K)), K1 (K1 bool_nm)], Lf]]
    (fut2_check.v) is concrete, so [ex_branch : ex_branch], and
    [ex_branch # Lf ==> Sm Lf].  [mix] rewrites it to
    [triage[Lf, K1 Bool, Lf]], which has no type.  So mix fails option
    A and even [app_typed]. *)
Definition ex_branch' : Combination := 'triage[Lf, 'K1 Bool, Lf].

Lemma ex_branch_typed_PO : infer PO @ ex_branch ==> Sm ex_branch.
Proof. apply concrete_is_self_typed; vm_compute; reflexivity. Qed.

Lemma ex_branch_app_PO : tp PO @ ex_branch @r Lf ==> Sm Lf.
Proof. by_run9. Qed.

Lemma ex_branch'_untyped_PO : forall T, ~ infer PO @ ex_branch' ==> Sm T.
Proof.
  intros T H; assert (H0 : infer PO @ ex_branch' ==> Lf) by by_run9.
  pose proof (eval_deterministic _ _ H _ H0); discriminate.
Qed.

Theorem mix_not_typed_optimiser :
  mix @ ex_branch ==> ex_branch' /\ infer PO @ ex_branch ==> Sm ex_branch /\
  tp PO @ ex_branch @r Lf ==> Sm Lf /\ (forall T, ~ infer PO @ ex_branch' ==> Sm T) /\
  ~ app_typed PO ex_branch ex_branch' /\ ~ typed_optimiser PO mix.
Proof.
  assert (Hm : mix @ ex_branch ==> ex_branch') by exact (proj1 (proj2 mix_unvisited_branch_untyped)).
  assert (Hna : ~ app_typed PO ex_branch ex_branch').
  { intro H; destruct (H _ _ _ ex_branch_typed_PO ex_branch_app_PO) as [Tq [Hq _]];
      exact (ex_branch'_untyped_PO Tq Hq). }
  split; [exact Hm|split; [exact ex_branch_typed_PO|split; [exact ex_branch_app_PO|]]].
  split; [exact ex_branch'_untyped_PO|split; [exact Hna|]].
  intros [_ H]; exact (Hna (H _ _ Hm)).
Qed.

(** ** opt_fun is a typed optimiser for OO, with Tq = Tp *)

Theorem opt_fun_typed_optimiser : typed_optimiser OO opt_fun.
Proof.
  split; [exact opt_fun_optimiser|].
  intros p q H; apply typed_pres_app_typed; intros Tp Hp; exists Tp; split; [|tauto].
  exact (optimisation_preserves_typing opt_fun p q Tp opt_fun_typed Hp H).
Qed.

(** Every member of Optimisation that is an optimiser is typed. *)
Corollary optimisation_typed_optimiser : forall u,
  infer OO @ u ==> Sm Optimisation -> optimiser u -> typed_optimiser OO u.
Proof.
  intros u Hu Ho; split; [exact Ho|].
  intros p q H; apply typed_pres_app_typed; intros Tp Hp; exists Tp; split; [|tauto].
  exact (optimisation_preserves_typing u p q Tp Hu Hp H).
Qed.
