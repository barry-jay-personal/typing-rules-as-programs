(** * Futamura probe 1, part B: a mix that evaluates static applications.

    In tree calculus a value has no redex, but a value can hold an
    application that needs no argument: in [S2[K1 a, K1 b]] the
    application [a @ b] is computed afresh at every use, since
    [S2[K1 a, K1 b] @ d = a @ b].  So is the application held by
    [wait[M,N] = S2[S2[K1 M, K1 N], I]].  The program [mix] walks a value
    and computes such applications once, in advance:

      mix Lf                  = Lf
      mix (Sm u)              = Sm u                    (u is data)
      mix (K1 y)              = K1 y                    (y is data)
      mix triage[f0,f1,f2]    = triage[f0, mix f1, mix f2]   (f0 is data)
      mix S2[g,f]             = simp (mix g) (mix f)

      simp (K1 a) (K1 b)      = K1 c   if a <> self_apply and a @ b => c
      simp (K1 a) I           = mix a                   (eta)
      simp g f                = S2[g,f]                 otherwise

    It descends only where its argument's subtrees are applied, never where
    they are returned as data, so every rewrite preserves the result of
    every application ([mix_ext]).  It stops at fixfunctions: the
    application [self_apply @ ...] inside [Z f] is never computed.  A tag
    [tagged[c,n] = S2[K1 c, S2[K, K1 n]]] is left alone, since its carrier
    is data under [K1].

    [mix] is concrete, so it is self-typed: [mix : mix].  It is not an
    update, and cannot be one ([update_fixes_concrete]). *)

From Stdlib Require Import String List Bool Lia Arith.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates data_types lists department lists_rt queries self_typing paper_ontology size_queries updates_paper.
Open Scope string_scope.
Set Default Proof Using "Type".

Local Opaque equal.
Local Notation PO := paper_ontology.

Ltac by_runX := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** ** B0. An update cannot change a concrete value *)

Theorem update_fixes_concrete : forall u v w, infer PO @ u ==> Sm Update -> concreteb v = true ->
  u @ v ==> w -> w = v.
Proof.
  intros u v w Hu Hv H.
  pose proof (concrete_is_self_typed PO v Hv) as Hs.
  pose proof (abstract_update_preserves_typing PO paper_ontology_sound PO_update u v w v Hu Hs H) as Hw.
  exact (concrete_type_forces PO v w Hv Hw).
Qed.

(** ** The program *)

Definition mkS (g f : Term) : Term := Val Lf @@ (Val Lf @@ g) @@ f.

(** [get_k1 @ t] is [Sm a] at [t = K1 a] and [Lf] elsewhere. *)
Definition get_k1 : Combination := 'triage[Lf, 'K1 Lf, 'triage[Lf, 'K1 ('K1 Lf), 'K1 ('K1 ('K1 Lf))]].
Definition k1_of (t : Combination) : Combination := match t with Fk Lf a => Sm a | _ => Lf end.
Lemma get_k1_spec : forall t, get_k1 @ t ==> k1_of t.
Proof. intros [|t|[|x|x y] b]; unfold get_k1; cbn; evaluate. Qed.

(** Delayed branches: each takes a dummy last argument. *)
Definition recapp : Combination := Eval cbv in to_tree (star "rec" (star "a" (star "z" (Ref "rec" @@ Ref "a")))).
Definition k1app : Combination := Eval cbv in to_tree (star "a" (star "b" (star "z" (''K @@ (Ref "a" @@ Ref "b"))))).

Definition idcase : Combination := Eval cbn -[equal recapp] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (op equal @@ Ref "f" @@ Val 'I @@ ''wait2[Val recapp, Ref "rec", Ref "a"]
       @@ (''K @@ mkS (''K @@ Ref "a") (Ref "f")) @@ Ref "z"))))).

Definition rule1 : Combination := Eval cbn -[equal k1app self_apply] in to_tree
  (star "a" (star "b" (star "f" (star "z"
    (op equal @@ Ref "a" @@ Val self_apply @@ (''K @@ mkS (''K @@ Ref "a") (Ref "f"))
       @@ ''wait2[Val k1app, Ref "a", Ref "b"] @@ Ref "z"))))).

Definition k1case : Combination := Eval cbn -[get_k1 idcase rule1] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (''triage[op idcase @@ Ref "rec" @@ Ref "a" @@ Ref "f",
              star "b" (op rule1 @@ Ref "a" @@ Ref "b" @@ Ref "f"),
              Val ('K1 ('K1 Lf))] @@ (op get_k1 @@ Ref "f") @@ Ref "z"))))).

Definition simp : Combination := Eval cbn -[get_k1 k1case] in to_tree
  (star "rec" (star "g" (star "f"
    (''triage[''K @@ mkS (Ref "g") (Ref "f"),
              star "a" (op k1case @@ Ref "rec" @@ Ref "a" @@ Ref "f"),
              Val ('K1 ('K1 Lf))] @@ (op get_k1 @@ Ref "g") @@ Val Lf)))).

Definition simp2 : Combination := Eval cbn -[simp] in to_tree
  (star "rec" (star "g" (star "y" (op simp @@ Ref "rec" @@ (Ref "rec" @@ Ref "g") @@ (Ref "rec" @@ Ref "y"))))).

Definition tri2 : Combination := Eval cbv in to_tree
  (star "rec" (star "f0" (star "f1" (star "y"
    (Val Lf @@ (Val Lf @@ Ref "f0" @@ (Ref "rec" @@ Ref "f1")) @@ (Ref "rec" @@ Ref "y")))))).

Definition mixb : Combination := Eval cbn -[simp2 tri2] in to_tree
  (star "rec" (star "v"
    (''triage[Val Lf,
              star "u" (Val Lf @@ Ref "u"),
              star "x" (star "y"
                (''triage[''K @@ Ref "y",
                          star "g" (op simp2 @@ Ref "rec" @@ Ref "g" @@ Ref "y"),
                          star "f0" (star "f1" (op tri2 @@ Ref "rec" @@ Ref "f0" @@ Ref "f1" @@ Ref "y"))]
                   @@ Ref "x"))]
       @@ Ref "v"))).

Definition mix : Combination := Z mixb.

Theorem mix_concrete : concreteb mix = true. Proof. vm_compute; reflexivity. Qed.
Theorem mix_self_typed : infer PO @ mix ==> Sm mix.
Proof. apply concrete_is_self_typed, mix_concrete. Qed.

(** ** The specification *)

(** [MIX v w]: [w] is what [mix] makes of [v]; [SIMP g f w]: [w] is
    what [simp] makes of [S2[g,f]] once [g] and [f] are mixed. *)
Inductive MIX : Combination -> Combination -> Prop :=
| M_leaf : MIX Lf Lf
| M_stem : forall u, MIX (Sm u) (Sm u)
| M_k1 : forall y, MIX (Fk Lf y) (Fk Lf y)
| M_tri : forall f0 f1 y f1' y', MIX f1 f1' -> MIX y y' -> MIX ('triage[f0,f1,y]) ('triage[f0,f1',y'])
| M_S : forall g f g' f' w, MIX g g' -> MIX f f' -> SIMP g' f' w -> MIX ('S2[g,f]) w
with SIMP : Combination -> Combination -> Combination -> Prop :=
| S_no : forall g f, k1_of g = Lf -> SIMP g f ('S2[g,f])
| S_redex : forall a b c, a <> self_apply -> a @ b ==> c -> SIMP ('K1 a) ('K1 b) ('K1 c)
| S_fix : forall b, SIMP ('K1 self_apply) ('K1 b) ('S2['K1 self_apply, 'K1 b])
| S_eta : forall a a', MIX a a' -> SIMP ('K1 a) 'I a'
| S_other : forall a f, k1_of f = Lf -> f <> 'I -> SIMP ('K1 a) f ('S2['K1 a, f]).

Scheme MIX_ind2 := Induction for MIX Sort Prop
with SIMP_ind2 := Induction for SIMP Sort Prop.

(** ** B1. Every rewrite preserves every application *)

Definition same_apps (v w : Combination) : Prop := forall d x, v @ d ==> x <-> w @ d ==> x.

Lemma same_apps_S2 : forall g f g' f', same_apps g g' -> same_apps f f' -> same_apps ('S2[g,f]) ('S2[g',f']).
Proof.
  intros g f g' f' Hg Hf d x; split; intros H; inv_out H;
    match goal with H : eval (Fk (Fk _ _) _) _ |- _ =>
      destruct (eval_pair_inv _ _ _ H) as [p [q [Hp [Hq Hx]]]] end;
    apply eval_s; eapply eval_appl; [apply Hg; exact Hp| |apply Hg; exact Hp|];
    eapply eval_appr; try (apply Hf; exact Hq); exact Hx.
Qed.

Theorem mix_ext : forall v w, MIX v w -> same_apps v w.
Proof.
  apply (MIX_ind2 (fun v w _ => same_apps v w) (fun g f w _ => same_apps ('S2[g,f]) w)).
  - intros d x; tauto.
  - intros u d x; tauto.
  - intros y d x; tauto.
  - intros f0 f1 y f1' y' _ H1 _ H2 d x; split; intros H; inv_out H; try constructor;
      try (apply H1; assumption);
      match goal with H : eval (Fk (Fk _ _) _) _ |- _ => inv_out H end;
      eapply eval_appl; try (apply H2; eassumption); eassumption.
  - intros g f g' f' w _ Hg _ Hf _ Hs d x. rewrite <- (Hs d x). apply same_apps_S2; assumption.
  - intros g f _ d x; tauto.
  - intros a b c _ Hab d x; split; intros H.
    + inv_out H. match goal with H : eval (Fk (Fk _ _) _) _ |- _ =>
        destruct (eval_pair_inv _ _ _ H) as [p [q [Hp [Hq Hx]]]] end.
      inv_out Hp; inv_out Hq. pose proof (eval_deterministic _ _ Hx _ Hab) as ->; constructor.
    + inv_out H. apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; [apply eval_k|exact Hab].
  - intros b d x; tauto.
  - intros a a' _ Ha d x; rewrite <- (Ha d x); split; intros H.
    + inv_out H. match goal with H : eval (Fk (Fk _ _) _) _ |- _ =>
        destruct (eval_pair_inv _ _ _ H) as [p [q [Hp [Hq Hx]]]] end.
      inv_out Hp. pose proof (eval_deterministic _ _ Hq _ (I_eval d)) as ->; exact Hx.
    + apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; [apply I_eval|exact H].
  - intros a f _ _ d x; tauto.
Qed.

(** ** B2. mix computes its specification *)

Ltac splitapp := repeat match goal with H : eval (Fk (Fk ?a ?b) (Sm ?c)) ?v |- _ =>
  let w := fresh "w" in let H1 := fresh "H" in let H2 := fresh "H" in
  destruct (appl_inv _ _ _ _ H) as [w [H1 H2]]; clear H end.

Lemma equal_bt' : forall p q, equal @ p @r q ==> (if combination_eq_dec p q then 'K else 'KI).
Proof. intros p q; destruct (combination_eq_dec p q) as [->|n]; [apply equal_eq|apply equal_neq, n]. Qed.

Lemma recapp_eval : forall r a z a', r @ a ==> a' -> 'wait2[recapp, r, a] @ z ==> a'.
Proof. intros; apply wait2_eval; unfold recapp; ev2. Qed.

Lemma k1app_eval : forall a b z c, a @ b ==> c -> 'wait2[k1app, a, b] @ z ==> 'K1 c.
Proof. intros; apply wait2_eval; unfold k1app; ev2. Qed.

Local Opaque get_k1 recapp k1app self_apply.

Lemma idcase_val_I : forall r a, idcase @ r @r a @r 'I ==> 'wait2[recapp, r, a].
Proof. intros r a; unfold idcase. pose proof (equal_eq 'I) as He. ev2. Qed.

Lemma idcase_val_other : forall r a f, f <> 'I -> idcase @ r @r a @r f ==> 'K1 ('S2['K1 a, f]).
Proof. intros r a f Hf; unfold idcase. pose proof (equal_neq _ _ Hf) as He. ev2. Qed.

Lemma rule1_val_redex : forall a b f, a <> self_apply -> rule1 @ a @r b @r f ==> 'wait2[k1app, a, b].
Proof. intros a b f Ha; unfold rule1. pose proof (equal_neq _ _ Ha) as He. ev2. Qed.

Lemma rule1_val_fix : forall b f, rule1 @ self_apply @r b @r f ==> 'K1 ('S2['K1 self_apply, f]).
Proof. intros b f; unfold rule1. pose proof (equal_eq self_apply) as He. ev2. Qed.

Lemma idcase_partial : forall r, exists p, idcase @ r ==> p.
Proof. intros r; unfold idcase; eexists; ev2. Qed.

Lemma rule1_partial : forall a, exists p, rule1 @ a ==> p.
Proof.
  intros a; unfold rule1; pose proof (equal_bt' a self_apply) as He.
  destruct (combination_eq_dec a self_apply); eexists; ev2.
Qed.

Local Opaque idcase rule1.

Lemma K1_not_I : forall b, 'K1 b <> 'I. Proof. discriminate. Qed.

Lemma k1case_val_k1 : forall r a b P, rule1 @ a @r b @r ('K1 b) ==> P -> k1case @ r @r a @r ('K1 b) ==> P.
Proof.
  intros r a b P H; unfold k1case. pose proof (get_k1_spec ('K1 b)) as Hg; cbn [k1_of] in Hg.
  pose proof (idcase_val_other r a _ (K1_not_I b)) as Hi. splitapp. ev2.
Qed.

Lemma k1case_val_other : forall r a f P, k1_of f = Lf -> idcase @ r @r a @r f ==> P -> k1case @ r @r a @r f ==> P.
Proof.
  intros r a f P Hk H; unfold k1case. pose proof (get_k1_spec f) as Hg; rewrite Hk in Hg.
  destruct (rule1_partial a) as [q Hq]. splitapp. ev2.
Qed.

Lemma k1case_partial : forall r, exists p, k1case @ r ==> p.
Proof. intros r; unfold k1case; destruct (idcase_partial r) as [q Hq]; eexists; ev2. Qed.

Local Opaque k1case.

Lemma simp_no : forall r g f, k1_of g = Lf -> simp @ r @r g @r f ==> 'S2[g,f].
Proof.
  intros r g f Hk; unfold simp. pose proof (get_k1_spec g) as Hg; rewrite Hk in Hg.
  destruct (k1case_partial r) as [q Hq]. ev2.
Qed.

Lemma simp_k1 : forall r a f P w, k1case @ r @r a @r f ==> P -> P @ Lf ==> w -> simp @ r @r ('K1 a) @r f ==> w.
Proof.
  intros r a f P w H1 H2; unfold simp. pose proof (get_k1_spec ('K1 a)) as Hg; cbn [k1_of] in Hg.
  destruct (k1case_partial r) as [q Hq]. splitapp. ev2.
Qed.

Lemma simp_partial : forall r, exists p, simp @ r ==> p.
Proof. intros r; unfold simp; destruct (k1case_partial r) as [q Hq]; eexists; ev2. Qed.

Local Opaque simp.

Lemma mix_unfold : forall v w, mixb @ mix @r v ==> w -> mix @ v ==> w.
Proof. intros; apply Z_unfold; assumption. Qed.


Lemma simp2_eval : forall g y g' y' w, mix @ g ==> g' -> mix @ y ==> y' -> simp @ mix @r g' @r y' ==> w ->
  simp2 @ mix @r g @r y ==> w.
Proof. intros; unfold simp2; destruct (simp_partial mix) as [q Hq]; splitapp; ev2. Qed.

Lemma tri2_eval : forall f0 f1 y f1' y', mix @ f1 ==> f1' -> mix @ y ==> y' ->
  tri2 @ mix @r f0 @r f1 @r y ==> 'triage[f0, f1', y'].
Proof. intros; unfold tri2; ev2. Qed.

Lemma simp2_partial : forall r, exists p, simp2 @ r ==> p.
Proof. intros r; unfold simp2; destruct (simp_partial r) as [q Hq]; eexists; ev2. Qed.
Lemma tri2_partial : forall r, exists p, tri2 @ r ==> p.
Proof. intros r; unfold tri2; eexists; ev2. Qed.
Lemma tri2_partial2 : forall r f0, exists p, tri2 @ r @r f0 ==> p.
Proof. intros r f0; unfold tri2; eexists; ev2. Qed.

Local Opaque simp2 tri2 mix.

Ltac mixpart := destruct (simp2_partial mix) as [q1 Hq1]; destruct (tri2_partial mix) as [q2 Hq2].

Lemma mix_leaf : mix @ Lf ==> Lf.
Proof. apply mix_unfold; unfold mixb; mixpart; ev2. Qed.

Lemma mix_stem : forall u, mix @ Sm u ==> Sm u.
Proof. intros; apply mix_unfold; unfold mixb; mixpart; ev2. Qed.

Lemma mix_k1 : forall y, mix @ ('K1 y) ==> 'K1 y.
Proof. intros; apply mix_unfold; unfold mixb; mixpart; ev2. Qed.

Lemma mix_S : forall g f w, simp2 @ mix @r g @r f ==> w -> mix @ 'S2[g,f] ==> w.
Proof. intros g f w H; apply mix_unfold; unfold mixb; mixpart. splitapp; ev2. Qed.

Lemma mix_tri : forall f0 f1 y w, tri2 @ mix @r f0 @r f1 @r y ==> w -> mix @ 'triage[f0,f1,y] ==> w.
Proof.
  intros f0 f1 y w H; apply mix_unfold; unfold mixb; mixpart.
  destruct (tri2_partial2 mix f0) as [q3 Hq3]. splitapp; ev2.
Qed.

Theorem mix_complete : forall v w, MIX v w -> mix @ v ==> w.
Proof.
  apply (MIX_ind2 (fun v w _ => mix @ v ==> w) (fun g f w _ => simp @ mix @r g @r f ==> w)).
  - apply mix_leaf.
  - apply mix_stem.
  - apply mix_k1.
  - intros f0 f1 y f1' y' _ H1 _ H2; apply mix_tri, tri2_eval; assumption.
  - intros g f g' f' w _ Hg _ Hf _ Hs; apply mix_S; eapply simp2_eval; eassumption.
  - intros g f Hk; apply simp_no, Hk.
  - intros a b c Ha Hab; eapply simp_k1; [apply k1case_val_k1, rule1_val_redex, Ha|apply k1app_eval, Hab].
  - intros b; eapply simp_k1; [apply k1case_val_k1, rule1_val_fix|apply eval_k].
  - intros a a' _ Ha; eapply simp_k1; [apply k1case_val_other; [reflexivity|apply idcase_val_I]|apply recapp_eval, Ha].
  - intros a f Hk Hf; eapply simp_k1; [apply k1case_val_other; [exact Hk|apply idcase_val_other, Hf]|apply eval_k].
Qed.

(** Whenever the specification relates [v] to [w], [mix] computes [w],
    and [w] applies as [v] does. *)
Corollary mix_correct : forall v w, MIX v w -> mix @ v ==> w /\ same_apps v w.
Proof. intros v w H; split; [apply mix_complete|apply mix_ext]; exact H. Qed.
(** ** Examples *)

Definition ex_redex : Combination := 'S2['K1 'K, 'K1 'K].      (* S2[K1 K, K1 K] @ d = K @ K = K1 K *)
Example mix_redex : mix @ ex_redex ==> 'K1 ('K1 'K). Proof. by_runX. Qed.

Definition ex_wait : Combination := 'wait['K, 'K].              (* wait[K,K] @ d = K @ K @ d = K *)
Example mix_wait : mix @ ex_wait ==> 'K1 'K. Proof. by_runX. Qed.

Example mix_Z : mix @ Z 'K ==> Z 'K. Proof. by_runX. Qed.
Example mix_tag : mix @ zero ==> zero. Proof. by_runX. Qed.
Example mix_I : mix @ 'I ==> 'I. Proof. by_runX. Qed.
