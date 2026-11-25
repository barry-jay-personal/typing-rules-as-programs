(** * Futamura probe 2, part 2: mix typed as an optimisation.

    A value's type copies its concrete parts, so any rewrite of a concrete
    part changes the value's type ([mix_changes_value_type]).  What [mix]
    can preserve is the type of an expression in which the rewritten value
    is a head (the operator of an application), as for the paper's
    [optimise] and [specialise_equal].

    The theorem [tmix_head_types]: if [h : H] and [H # U ==> Sm R] and
    [mix] rewrites [h] to [h'] under the restriction [TMIX], then
    [h' : H'] with [H' # U ==> Sm R].

    No condition is needed on the static applications [a @ b] that [mix]
    computes in [S2[K1 a, K1 b]]: every such application on the S2 spine
    of a head is visited by the type application [H # U], so it is a
    typed application, and soundness gives its value the predicted type.
    The restriction [TMIX] asks three things; each excludes a rewrite
    that keeps every result but loses the type (fut2_check.v):
    - where [mix] rebuilds a fork [S2[g',f']] from rewritten parts, the
      fork is not a tag or a label unless the original was
      ([mix_creates_label_untyped]);
    - a rewritten triage has a value type (a branch may be one that the
      type application never visits, so its typability is not inherited,
      [mix_unvisited_branch_untyped]);
    - the left part of a rewritten triage's type is not reserved unless
      the original's was ([mix_triage_left_untyped]). *)

From Stdlib Require Import String List Bool Lia Arith.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing paper_ontology specialise_rt fut_mix fut_mix_sound3.
Open Scope string_scope.
Set Default Proof Using "Type".

Local Notation PO := paper_ontology.
Ltac by_runM := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** ** mix is a function *)

Lemma MIX_det : forall v w1 w2, MIX v w1 -> MIX v w2 -> w1 = w2.
Proof.
  intros v w1 w2 H1 H2.
  exact (eval_deterministic _ _ (mix_complete _ _ H1) _ (mix_complete _ _ H2)).
Qed.

Lemma MIX_tag : forall c n, MIX ('tagged[c,n]) ('tagged[c,n]).
Proof.
  intros c n. eapply M_S; [apply M_k1| |].
  - eapply M_S; [apply M_stem|apply M_k1|apply S_no; reflexivity].
  - apply S_other; [reflexivity|discriminate].
Qed.

(** ** The restriction *)

Section Restriction.
Variable O : Combination.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).
Local Notation "F # U" := (tp O @ F @r U) (at level 45, left associativity).

Inductive TMIX : Combination -> Combination -> Prop :=
| T_leaf : TMIX Lf Lf
| T_stem : forall u, TMIX (Sm u) (Sm u)
| T_k1 : forall y, TMIX (Fk Lf y) (Fk Lf y)
| T_tri : forall f0 f1 y f1' y', TMIX f1 f1' -> TMIX y y' ->
    (exists H', 'triage[f0,f1',y'] : H') ->
    (forall X1 X1', Fk f0 f1 : X1 -> Fk f0 f1' : X1' -> reservedb X1 = false -> reservedb X1' = false) ->
    TMIX ('triage[f0,f1,y]) ('triage[f0,f1',y'])
| T_S : forall g f g' f' w, TMIX g g' -> TMIX f f' -> TSIMP g' f' w ->
    (reservedb ('S2[g,f]) = false -> w = 'S2[g',f'] -> reservedb w = false) ->
    TMIX ('S2[g,f]) w
with TSIMP : Combination -> Combination -> Combination -> Prop :=
| TS_no : forall g f, k1_of g = Lf -> TSIMP g f ('S2[g,f])
| TS_redex : forall a b c, a <> self_apply -> a @ b ==> c -> TSIMP ('K1 a) ('K1 b) ('K1 c)
| TS_fix : forall b, TSIMP ('K1 self_apply) ('K1 b) ('S2['K1 self_apply, 'K1 b])
| TS_eta : forall a a', TMIX a a' -> TSIMP ('K1 a) 'I a'
| TS_other : forall a f, k1_of f = Lf -> f <> 'I -> TSIMP ('K1 a) f ('S2['K1 a, f]).

Scheme TMIX_ind2 := Induction for TMIX Sort Prop
with TSIMP_ind2 := Induction for TSIMP Sort Prop.

Lemma TMIX_MIX : forall v w, TMIX v w -> MIX v w.
Proof.
  apply (TMIX_ind2 (fun v w _ => MIX v w) (fun g f w _ => SIMP g f w)); intros.
  - apply M_leaf.
  - apply M_stem.
  - apply M_k1.
  - apply M_tri; assumption.
  - eapply M_S; eassumption.
  - apply S_no; assumption.
  - apply S_redex; assumption.
  - apply S_fix.
  - apply S_eta; assumption.
  - apply S_other; assumption.
Qed.


(** ** Typing lemmas *)

Lemma label_of_typed : forall v V, v : V -> label_of v = None.
Proof.
  intros v V H; destruct (label_of v) as [n|] eqn:E; [|reflexivity].
  apply label_of_some in E; subst; exfalso; exact (bare_label_untyped O n V H).
Qed.

Lemma reserved_typed_untagged : forall v V, v : V -> tag_of v = None -> reservedb v = false.
Proof. intros v V H Ht; unfold reservedb; rewrite Ht, (label_of_typed v V H); reflexivity. Qed.

Lemma type_K1_inv : forall a G, 'K1 a : G -> exists A, G = 'K1 A /\ a : A.
Proof.
  intros a G H; apply infer_inv in H; inversion H as [| | |u1 u2 U1 U2 Ht H1 H2 HL]; subst.
  pose proof (eval_deterministic _ _ H1 _ (infer_leaf O)) as E; inversion E; subst.
  eexists; split; [reflexivity|eassumption].
Qed.

Lemma tp_K1_inv : forall A U R, ('K1 A) # U ==> Sm R -> R = A.
Proof. intros A U R H; apply tp_inv in H; inversion H; subst; auto. Qed.

Lemma tp_S2_inv : forall G F U R, label_of ('S2[G,F]) = None -> 'S2[G,F] # U ==> Sm R ->
  exists V W, G # U ==> Sm V /\ F # U ==> Sm W /\ V # W ==> Sm R.
Proof.
  intros G F U R HL H; apply tp_inv in H; inversion H; subst.
  - rewrite label_of_label in HL; discriminate.
  - unfold app in *; eauto.
Qed.

(** A typed fork [S2[g,f]] that is not reserved has type [S2[G,F]]. *)
Lemma S2_typed : forall g f G F, reservedb ('S2[g,f]) = false -> g : G -> f : F ->
  'S2[g,f] : 'S2[G,F] /\ label_of ('S2[G,F]) = None.
Proof.
  intros g f G F Hr Hg Hf.
  assert (Ht : tag_of ('S2[g,f]) = None) by (unfold reservedb in Hr; destruct (tag_of _); [discriminate|reflexivity]).
  assert (Hl : label_of ('S2[g,f]) = None) by (unfold reservedb in Hr; destruct (tag_of _), (label_of _); first [discriminate|reflexivity]).
  assert (HL : label_pair (Sm G) F = false).
  { destruct (label_pair (Sm G) F) eqn:E; [|reflexivity].
    destruct G as [|[|x|x y]|x y]; try discriminate; destruct F as [| |[|x|x y] N]; try discriminate.
    destruct (type_Sm_inv O g _ Hg) as [u [-> Hu]]. pose proof (type_Lf_inv O u Hu) as ->.
    destruct (type_Fk_inv O f _ _ Hf) as [[m Em]|[u1 [u2 [-> [_ [H1 _]]]]]]; [discriminate|].
    pose proof (type_Lf_inv O u1 H1) as ->. cbn in Hl; discriminate. }
  split.
  - apply infer_fork; [exact Ht|apply infer_stem, Hg|exact Hf|exact HL].
  - rewrite label_pair_of in HL. destruct (label_of (Fk (Sm G) F)); [discriminate|reflexivity].
Qed.

(** *** Partial type applications exist at the types of values *)

Local Opaque get_label resv label_tst elim_of.

Lemma fk_reserved : forall rec X1 X2 Y p1 p2, reservedb (Fk X1 X2) = true ->
  rec @ X2 ==> p1 -> rec @ Y ==> p2 -> exists q, fk_cl @ rec @r Fk X1 X2 @r Y ==> q.
Proof.
  intros rec X1 X2 Y p1 p2 HR H1 H2; destruct (s_partial rec) as [a Ha]; destruct (tri_partial rec) as [b Hb].
  destruct (tri_cl_partial rec X1 X2 Y p1 p2 H1 H2) as [t Ht].
  destruct (resv_spec (Fk X1 X2)) as [r [Hr Hiff]].
  destruct r as [|r|r1 r2]; [rewrite (proj1 Hiff eq_refl) in HR; discriminate| |];
    unfold fk_cl; eexists; ev3.
Qed.

Lemma abs_partial2 : forall n D, O @ n @r tp O ==> Sm D -> exists p, abs_cl O @ tp O @r n ==> p.
Proof. intros n D H. unfold abs_cl; eexists; ev3. Qed.

Lemma tp_partial_label : forall n D, O @ n @r tp O ==> Sm D -> exists p, tp O @ 'label[n] ==> p.
Proof.
  intros n D H; destruct (abs_partial2 n D H) as [p Hp]; exists p.
  pose proof (get_label_spec ('label[n])) as HL; cbn in HL.
  destruct (ord_partial (tp O)) as [q Hq'].
  unfold tp at 1; apply Z_unfold; fold (tp O).
  unfold tp_body; ev2.
Qed.

Lemma tp_partial_typed : forall v F, v : F -> exists p, tp O @ F ==> p.
Proof.
  assert (H : forall k v F, tree_size v < k -> v : F -> exists p, tp O @ F ==> p).
  { induction k as [|k IH]; intros v F Hk Hv; [lia|].
    apply infer_inv in Hv; inversion Hv as [|u U Hu|f n F0 D Hc Hf HD HG|u1 u2 U1 U2 Ht H1 H2 HL]; subst.
    - eexists; apply tp_head_ord; [reflexivity|apply ord_leaf].
    - destruct (stem_cl_partial U) as [p Hp]; exists p; apply tp_stem_head, Hp.
    - exact (tp_partial_label n D HD).
    - assert (HLo : label_of (Fk U1 U2) = None)
        by (rewrite label_pair_of in HL; destruct (label_of (Fk U1 U2)); [discriminate|reflexivity]).
      destruct (IH u2 U2 ltac:(cbn in Hk; lia) H2) as [p2 Hp2].
      destruct (reservedb U1) eqn:ER.
      + destruct U1 as [| |X1 X2]; [unfold reservedb in ER; cbn in ER; discriminate|unfold reservedb in ER; cbn in ER; discriminate|].
        assert (HX2 : exists p1, tp O @ X2 ==> p1).
        { destruct (type_Fk_inv O u1 X1 X2 H1) as [[m Em]|[w1 [w2 [-> [_ [_ [Hw2 _]]]]]]].
          - inversion Em; subst. eexists; apply tp_head_ord; [reflexivity|apply ord_fork, fk_K1].
          - exact (IH w2 X2 ltac:(cbn in Hk; lia) Hw2). }
        destruct HX2 as [p1 Hp1].
        destruct (fk_reserved (tp O) X1 X2 U2 p1 p2 ER Hp1 Hp2) as [q Hq].
        exists q; apply tp_head_ord; [exact HLo|apply ord_fork, Hq].
      + destruct U1 as [|G|F0 F1].
        * eexists; apply tp_head_ord; [exact HLo|apply ord_fork, fk_K1].
        * destruct (type_Sm_inv O u1 G H1) as [u [-> Hu]].
          destruct (IH u G ltac:(cbn in Hk; lia) Hu) as [pG HpG].
          destruct (s_cl_partial3 (tp O) G U2 pG p2 HpG Hp2) as [q Hq].
          exists q; apply tp_head_ord; [exact HLo|apply ord_fork, fk_S2, Hq].
        * destruct (type_Fk_inv O u1 F0 F1 H1) as [[m Em]|[x0 [x1 [-> [_ [_ [Hx1 _]]]]]]].
          { rewrite Em in ER; unfold reservedb in ER; cbn in ER; discriminate. }
          destruct (IH x1 F1 ltac:(cbn in Hk; lia) Hx1) as [p1 Hp1].
          destruct (tri_cl_partial (tp O) F0 F1 U2 p1 p2 Hp1 Hp2) as [q Hq].
          exists q; apply tp_head_ord; [exact HLo|apply ord_fork, fk_tri; [exact ER|exact Hq]]. }
  intros v F; apply (H (S (tree_size v))); lia.
Qed.

(** *** Triage at the type level, for types of values *)

Lemma tp_tri_leaf_g : forall F0 F1 F2 p1 p2, reservedb (Fk F0 F1) = false ->
  tp O @ F1 ==> p1 -> tp O @ F2 ==> p2 -> 'triage[F0,F1,F2] # Lf ==> Sm F0.
Proof.
  intros F0 F1 F2 p1 p2 HR Hp1 Hp2.
  destruct (appl_inv _ _ _ _ (tri_fwd_leaf (tp O) F0 F1 F2 p1 p2 Hp1 Hp2)) as [q [Hq Hq']].
  eapply eval_appl; [apply tp_head_ord; [reflexivity|apply ord_fork, fk_tri; [exact HR|exact Hq]]|exact Hq'].
Qed.

Lemma tp_tri_stem_g : forall F0 F1 F2 X v p2, reservedb (Fk F0 F1) = false ->
  F1 # X ==> v -> tp O @ F2 ==> p2 -> 'triage[F0,F1,F2] # Sm X ==> v.
Proof.
  intros F0 F1 F2 X v p2 HR H Hp2.
  destruct (appl_inv _ _ _ _ (tri_fwd_stem (tp O) F0 F1 F2 X v p2 H Hp2)) as [q [Hq Hq']].
  eapply eval_appl; [apply tp_head_ord; [reflexivity|apply ord_fork, fk_tri; [exact HR|exact Hq]]|exact Hq'].
Qed.

Lemma tp_tri_fork_g : forall F0 F1 F2 X Y G v p1, reservedb (Fk F0 F1) = false -> label_of (Fk X Y) = None ->
  tp O @ F1 ==> p1 -> F2 # X ==> Sm G -> G # Y ==> v -> 'triage[F0,F1,F2] # Fk X Y ==> v.
Proof.
  intros F0 F1 F2 X Y G v p1 HR HL Hp1 H2 H3.
  destruct (appl_inv _ _ _ _ (tri_fwd_fork (tp O) F0 F1 F2 X Y G v p1 HL Hp1 H2 H3)) as [q [Hq Hq']].
  eapply eval_appl; [apply tp_head_ord; [reflexivity|apply ord_fork, fk_tri; [exact HR|exact Hq]]|exact Hq'].
Qed.

(** ** The theorem: mix preserves the type application of a head *)

Hypothesis HO : ontology_sound O.

Definition Pm (h h' : Combination) : Prop :=
  forall H U R, h : H -> H # U ==> Sm R -> exists H', h' : H' /\ H' # U ==> Sm R.

Definition Ps (g' f' w : Combination) : Prop :=
  forall G' F' U V W R, g' : G' -> f' : F' -> G' # U ==> Sm V -> F' # U ==> Sm W -> V # W ==> Sm R ->
    (w = 'S2[g',f'] -> reservedb w = false) -> exists W', w : W' /\ W' # U ==> Sm R.

Lemma Ps_S2 : forall g' f', Ps g' f' ('S2[g',f']).
Proof.
  intros g' f' G' F' U V W R Hg Hf HV HW HR Hr.
  destruct (S2_typed g' f' G' F' (Hr eq_refl) Hg Hf) as [Ht HL].
  exists ('S2[G',F']); split; [exact Ht|exact (tp_S2_fwd O G' F' U V W R HL HV HW HR)].
Qed.

Theorem tmix_head_types : forall h h', TMIX h h' -> Pm h h'.
Proof using HO.
  apply (TMIX_ind2 (fun h h' _ => Pm h h') (fun g f w _ => Ps g f w)).
  - intros H U R Hh HR; eauto.
  - intros u H U R Hh HR; eauto.
  - intros y H U R Hh HR; eauto.
  - (* triage *)
    intros f0 f1 y f1' y' T1 IH1 T2 IH2 [H' Hout] Hres H U R Hh HR.
    apply infer_inv in Hh; inversion Hh as [| | |a b X1 F2 Ht Ha Hb HL]; subst.
    assert (Hpre : exists F0 F1, X1 = Fk F0 F1 /\ f0 : F0 /\ f1 : F1 /\ reservedb (Fk F0 F1) = false).
    { destruct (tag_of (Fk f0 f1)) as [[c n]|] eqn:Etg.
      - apply tag_of_some in Etg; rewrite Etg in Ha. apply infer_inv in Ha; inversion Ha; subst.
        + apply tp_inv in HR; inversion HR; subst; unfold reservedb in *; cbn in *; discriminate.
        + match goal with E : tag_of _ = None |- _ => cbn in E; discriminate end.
      - apply infer_inv in Ha as Ha2; inversion Ha2; subst; [cbn in Etg; discriminate|].
        do 2 eexists; split; [reflexivity|split; [eassumption|split; [eassumption|]]].
        apply tp_inv in HR; inversion HR; subst; assumption. }
    destruct Hpre as [F0 [F1 [-> [H0 [H1 Hr]]]]].
    apply infer_inv in Hout as Hout'; inversion Hout' as [| | |a b X1' F2' Ht' Ha' Hb' HL']; subst.
    pose proof (Hres _ _ Ha Ha' Hr) as Hr'.
    assert (Hf1' : exists F1', X1' = Fk F0 F1' /\ f1' : F1').
    { apply infer_inv in Ha' as Ha2; inversion Ha2; subst; [unfold reservedb in Hr'; cbn in Hr'; discriminate|].
      match goal with H0' : infer O @ f0 ==> Sm ?A0, H1' : infer O @ f1' ==> Sm ?A1 |- _ =>
        pose proof (eval_deterministic _ _ H0' _ H0) as E0; inversion E0; subst; exists A1; split; [reflexivity|assumption] end. }
    destruct Hf1' as [F1' [-> Hf1t]].
    exists ('triage[F0,F1',F2']); split; [exact Hout|].
    destruct (tp_partial_typed f1' F1' Hf1t) as [p1 Hp1].
    destruct (tp_partial_typed y' F2' Hb') as [p2 Hp2].
    apply tp_inv in HR; inversion HR; subst.
    + eapply tp_tri_leaf_g; eassumption.
    + unfold app in *. destruct (IH1 F1 _ _ H1 ltac:(eassumption)) as [F1'' [Hx Happ]].
      pose proof (eval_deterministic _ _ Hx _ Hf1t) as E; inversion E; subst.
      eapply tp_tri_stem_g; eassumption.
    + unfold app in *. destruct (IH2 F2 _ _ Hb ltac:(eassumption)) as [F2'' [Hx Happ]].
      pose proof (eval_deterministic _ _ Hx _ Hb') as E; inversion E; subst.
      eapply tp_tri_fork_g; eassumption.
  - (* S2 *)
    intros g f g' f' w Tg IHg Tf IHf Ts IHs Hres H U R Hh HR.
    destruct (tag_of ('S2[g,f])) as [[c n]|] eqn:Etg.
    + apply tag_of_some in Etg; inversion Etg; subst.
      pose proof (MIX_det _ _ _ (TMIX_MIX _ _ (T_S _ _ _ _ _ Tg Tf Ts Hres)) (MIX_tag c n)) as ->.
      eauto.
    + pose proof (reserved_typed_untagged _ _ Hh Etg) as Hr0.
      apply infer_inv in Hh; inversion Hh as [| | |a b X1 F Ht Ha Hb HL]; subst; [cbn in Etg; discriminate|].
      apply infer_inv in Ha; inversion Ha as [|u G Hg| |]; subst.
      assert (HLo : label_of ('S2[G,F]) = None)
        by (rewrite label_pair_of in HL; destruct (label_of _); [discriminate|reflexivity]).
      destruct (tp_S2_inv G F U R HLo HR) as [V [W [HV [HW HVW]]]].
      destruct (IHg G U V Hg HV) as [G' [Hg' HV']].
      destruct (IHf F U W Hb HW) as [F' [Hf' HW']].
      exact (IHs G' F' U V W R Hg' Hf' HV' HW' HVW (Hres Hr0)).
  - intros g f _; apply Ps_S2.
  - (* redex *)
    intros a b c Ha Hab G' F' U V W R Hg Hf HV HW HR _.
    destruct (type_K1_inv a G' Hg) as [A [-> HA]].
    destruct (type_K1_inv b F' Hf) as [B [-> HB]].
    pose proof (tp_K1_inv _ _ _ HV) as ->; pose proof (tp_K1_inv _ _ _ HW) as ->.
    pose proof (tp_sound O HO a b c A B R HA HB HR Hab) as Hc.
    exists ('K1 R); split; [apply infer_fork; [reflexivity|apply infer_leaf|exact Hc|reflexivity]|apply tp_K1_fwd].
  - intros b; apply Ps_S2.
  - (* eta *)
    intros a a' Ta IHa G' F' U V W R Hg Hf HV HW HR _.
    destruct (type_K1_inv a G' Hg) as [A [-> HA]].
    pose proof (tp_K1_inv _ _ _ HV) as ->.
    pose proof (eval_deterministic _ _ Hf _ (I_self_typed O)) as E; inversion E; subst F'.
    pose proof (eval_deterministic _ _ HW _ (app_I O U)) as E2; inversion E2; subst W.
    exact (IHa A U R HA HR).
  - intros a f _ _; apply Ps_S2.
Qed.

End Restriction.

(** ** Expressions *)

(** [MIXE e e']: [mix] rewrites each head of [e], and nothing else. *)
Inductive MIXE : Combination -> Combination -> Prop :=
| E_leaf : MIXE Lf Lf
| E_val : forall v, MIXE (Sm v) (Sm v)
| E_lf : forall e2 e2', MIXE e2 e2' -> MIXE (Fk Lf e2) (Fk Lf e2')
| E_head : forall v v' e2 e2', MIX v v' -> MIXE e2 e2' -> MIXE (Fk (Sm v) e2) (Fk (Sm v') e2')
| E_app : forall a b e2 a' e2', MIXE (Fk a b) a' -> MIXE e2 e2' -> MIXE (Fk (Fk a b) e2) (Fk a' e2').

Lemma MIXE_det : forall e e1, MIXE e e1 -> forall e2, MIXE e e2 -> e1 = e2.
Proof.
  intros e e1 H; induction H; intros e3 H3; inversion H3; subst.
  - reflexivity.
  - reflexivity.
  - f_equal; apply IHMIXE; assumption.
  - f_equal; [f_equal; eapply MIX_det; eassumption|apply IHMIXE; assumption].
  - f_equal; [apply IHMIXE1|apply IHMIXE2]; assumption.
Qed.

Section Heads.
Variable O : Combination.

(** Every head of [e] is rewritten within the restriction. *)
Fixpoint heads_tmix (e : Combination) : Prop :=
  match e with
  | Fk (Sm v) e2 => (exists v', TMIX O v v') /\ heads_tmix e2
  | Fk e1 e2 => heads_tmix e1 /\ heads_tmix e2
  | _ => True
  end.

Lemma heads_tmix_MIXE : forall e, heads_tmix e -> exists e', MIXE e e'.
Proof.
  induction e as [|u _|e1 IH1 e2 IH2]; intro H; [eexists; constructor|eexists; constructor|].
  destruct e1 as [|v|a b]; cbn in H.
  - destruct H as [_ H2]; destruct (IH2 H2) as [e2' He2]; eexists; constructor; eauto.
  - destruct H as [[v' Hv] H2]; destruct (IH2 H2) as [e2' He2]; eexists; apply E_head; [apply (TMIX_MIX O); exact Hv|exact He2].
  - destruct H as [H1 H2]; destruct (IH1 H1) as [a' Ha]; destruct (IH2 H2) as [e2' He2]; eexists; apply E_app; eauto.
Qed.

Theorem mixe_preserves_expression_typing : ontology_sound O -> forall e e' T,
  infer_expression O @ e ==> Sm T -> heads_tmix e -> MIXE e e' -> infer_expression O @ e' ==> Sm T.
Proof.
  intros HO e; induction e as [|u _|e1 IH1 e2 IH2]; intros e' T H Hh Hm.
  - inversion Hm; subst; exact H.
  - inversion Hm; subst; exact H.
  - destruct (ie_inv O _ _ H) as [[u [E _]]|[e1' [e2' [T1 [T2 [E [H1 [H2 Happ]]]]]]]]; [discriminate|].
    inversion E; subst e1' e2'; clear E.
    inversion Hm as [| |x2 x2' Hx2|v0 v' x2 x2' Hv0 Hx2|a b x2 a' x2' Ha Hx2]; subst.
    + destruct (ie_inv O _ _ H1) as [[u [E _]]|[x [y [_ [_ [E _]]]]]]; discriminate.
    + cbn in Hh; destruct Hh as [[v'' Hv] Hh2].
      pose proof (MIX_det _ _ _ (TMIX_MIX O _ _ Hv) Hv0) as ->.
      destruct (ie_inv O _ _ H1) as [[u' [E Hu']]|[x [y [_ [_ [E _]]]]]]; [|discriminate].
      inversion E; subst u'; clear E.
      destruct (tmix_head_types O HO v0 _ Hv T1 T2 T Hu' Happ) as [H' [Hv' Happ']].
      eapply ie_fork; [apply ie_stem; exact Hv'|exact (IH2 _ T2 H2 Hh2 Hx2)|exact Happ'].
    + cbn in Hh; destruct Hh as [Hh1 Hh2].
      eapply ie_fork; [exact (IH1 _ T1 H1 Hh1 Ha)|exact (IH2 _ T2 H2 Hh2 Hx2)|exact Happ].
Qed.
End Heads.

(** ** The program *)

Definition mixe_body : Combination := Eval cbn -[mix] in to_tree
  (star "rec"
     (''triage [Val Lf, Val Lf,
        star "e1" (star "e2"
          (Val Lf @@ (''triage [Val Lf,
                                star "u" (Val Lf @@ (Val mix @@ Ref "u")),
                                star "a" (star "b" (Ref "rec" @@ (Val Lf @@ Ref "a" @@ Ref "b")))]
                        @@ Ref "e1")
                  @@ (Ref "rec" @@ Ref "e2")))])).
Definition mixe : Combination := Z mixe_body.

Local Opaque mix.
Lemma mixe_complete : forall e e', MIXE e e' -> mixe @ e ==> e'.
Proof.
  intros e e' H; induction H.
  - unfold mixe; eapply Z_unfold; cbv -[mix Z]; evaluate.
  - unfold mixe; eapply Z_unfold; cbv -[mix Z]; evaluate.
  - unfold mixe; eapply Z_unfold; cbv -[mix Z]; evaluate.
  - pose proof (mix_complete _ _ H) as Hv.
    unfold mixe; eapply Z_unfold; cbv -[mix Z]; evaluate.
  - unfold mixe; eapply Z_unfold; cbv -[mix Z]; evaluate.
Qed.
Local Transparent mix.

Lemma mixe_concrete : concreteb mixe = true.
Proof. vm_compute; reflexivity. Qed.

(** The paper's form (compare [specialise_typed] and [optimise_typed]). *)
Theorem mixe_typed : forall O, ontology_sound O ->
  infer O @ mixe ==> Sm mixe /\
  (forall e e' T, infer_expression O @ e ==> Sm T -> heads_tmix O e -> mixe @ e ==> e' ->
     infer_expression O @ e' ==> Sm T).
Proof.
  intros O HO; split; [apply concrete_is_self_typed, mixe_concrete|].
  intros e e' T H Hh He.
  destruct (heads_tmix_MIXE O e Hh) as [e'' Hm].
  pose proof (eval_deterministic _ _ He _ (mixe_complete _ _ Hm)) as ->.
  exact (mixe_preserves_expression_typing O HO e e'' T H Hh Hm).
Qed.

Corollary mixe_typed_PO : forall e e' T, infer_expression PO @ e ==> Sm T -> heads_tmix PO e ->
  mixe @ e ==> e' -> infer_expression PO @ e' ==> Sm T.
Proof. exact (proj2 (mixe_typed PO paper_ontology_sound)). Qed.

(** A head rewritten by [mix] directly. *)
Corollary mix_head_typed : forall O, ontology_sound O -> forall h h' t H U T,
  infer O @ h ==> Sm H -> infer O @ t ==> Sm U -> tp O @ H @r U ==> Sm T ->
  (exists h'', TMIX O h h'') -> mix @ h ==> h' -> infer_expression O @ (h' @ t) ==> Sm T.
Proof.
  intros O HO h h' t H U T Hh Ht HT [h'' Hm] Hmix.
  pose proof (MIX_det _ _ _ (proj1 (mix_iff_spec _ _) Hmix) (TMIX_MIX O _ _ Hm)) as ->.
  destruct (tmix_head_types O HO h h'' Hm H U T Hh HT) as [H' [Hh' HT']].
  eapply ie_fork; [apply ie_stem; exact Hh'|apply ie_stem; exact Ht|exact HT'].
Qed.
