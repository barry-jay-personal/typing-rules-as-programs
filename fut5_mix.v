(** * Futamura probe 5, part A: mix with the pair rule.

    [mix2] extends [mix] (fut_mix.v) by one rewrite.  The uncurry form of
    [a] is [S2[I, K1 a]] (so [S2[I,K1 a] @ p = p @ a]), and the value of
    [pair @ s] is [pairv s].  Since

      S2[K1 (S2[I,K1 c]), pairv s] @ d = (s '* d) @ c = c @ s @ d,

    the tree [S2[K1 (S2[I,K1 c]), pairv s]] is replaced by what [mix2]
    makes of the value of [c @ s].  The rules for [S2[K1 a, f]], once
    [K1 a] and [f] are mixed, are tried in this order:

      f = K1 b                    static rule (a <> self_apply) / fixpoint guard
      f = I                       eta:  mix2 a
      a = S2[I,K1 c], f = pairv s pair rule: mix2 (value of c @ s)
      otherwise                   residual S2[K1 a, f]

    The pair rule recognises its redex structurally: a shape checker
    [shape_chk], built from triages by [chkc], tests that [Fk a f] has
    the shape [Fk (S2[I,K1 _]) (pairv _)], looking only at the nodes the
    shape fixes; then [c] and [s] are read off [a] and [f].  No [equal]
    test is made.  (Version 1, which compared [Fk a f] with the rebuilt
    [Fk (S2[I,K1 c]) (pair @ s)] by [equal], is in prev/fut5_mix_v1.v.) *)

From Stdlib Require Import String List Bool.
Import ListNotations.
From BigStep Require Import tree typing functions fut_mix.
Open Scope string_scope.
Set Default Proof Using "Type".

(** ** Pairs *)

Definition pairv (s : Combination) : Combination := 'S2['K1 ('S1 'S2['I,'K1 s]), 'K].

Lemma pair_eval : forall s, 'pair @ s ==> pairv s.
Proof. intros s; unfold pair_comb, pairv; evaluate. Qed.

Lemma pairv_apply : forall s d, pairv s @ d ==> (s '* d).
Proof. intros s d; unfold pairv; evaluate. Qed.

(** ** Readers *)

Definition get_u : Combination := 'triage[Lf, 'I, 'K1 ('K1 Lf)].
Definition stem_of (t : Combination) : Combination := match t with Sm u => u | _ => Lf end.
Lemma get_u_spec : forall t, get_u @ t ==> stem_of t.
Proof. intros [|t|a b]; unfold get_u; evaluate. Qed.

Lemma comp_eval : forall g f x y v, f @ x ==> y -> g @ y ==> v -> (g 'C f) @ x ==> v.
Proof. intros; apply eval_s; eapply eval_appl; [apply eval_k|]; eapply eval_appr; eassumption. Qed.

(** [rc] reads [c] off [S2[I,K1 c]]; [rs] reads [s] off [pairv s]. *)
Definition rc : Combination := get_r 'C get_r.
Definition rc_fn (a : Combination) : Combination := right_of (right_of a).
Lemma rc_spec : forall a, rc @ a ==> rc_fn a.
Proof. intros a; unfold rc; eapply comp_eval; apply get_r_spec. Qed.

Definition rs : Combination :=
  get_r 'C (get_r 'C (get_u 'C (get_u 'C (get_r 'C (get_u 'C get_l))))).
Definition rs_fn (f : Combination) : Combination :=
  right_of (right_of (stem_of (stem_of (right_of (stem_of (left_of f)))))).
Lemma rs_spec : forall f, rs @ f ==> rs_fn f.
Proof.
  intros f; unfold rs.
  repeat (eapply comp_eval; [|first [apply get_r_spec|apply get_u_spec]]).
  apply get_l_spec.
Qed.

Lemma rc_uncurry : forall c, rc_fn ('S2['I,'K1 c]) = c. Proof. reflexivity. Qed.
Lemma rs_pairv : forall s, rs_fn (pairv s) = s. Proof. reflexivity. Qed.

(** ** Shape checking *)

(** Patterns: [PAny] matches any tree. *)
Inductive pat : Set := PAny | PLf | PSm (p : pat) | PFk (p q : pat).

Fixpoint matchb (p : pat) (t : Combination) : bool :=
  match p, t with
  | PAny, _ => true
  | PLf, Lf => true
  | PSm p', Sm t' => matchb p' t'
  | PFk p1 p2, Fk t1 t2 => matchb p1 t1 && matchb p2 t2
  | _, _ => false
  end.

(** [and2 A B @ x @ y = A x (B y) KI]. *)
Definition and2 (A B : Combination) : Combination :=
  to_tree (star "x" (star "y" (Val A @@ Ref "x" @@ (Val B @@ Ref "y") @@ Val 'KI))).

Fixpoint chkc (p : pat) : Combination :=
  match p with
  | PAny => 'K1 'K
  | PLf => 'triage['K, 'K1 'KI, 'K1 ('K1 'KI)]
  | PSm p' => 'triage['KI, chkc p', 'K1 ('K1 'KI)]
  | PFk p1 p2 => 'triage['KI, 'K1 'KI, and2 (chkc p1) (chkc p2)]
  end.

Lemma chk_spec : forall p t, chkc p @ t ==> (if matchb p t then 'K else 'KI).
Proof.
  induction p as [| |p IH|p1 IH1 p2 IH2]; intros [|t|t1 t2]; cbn [chkc matchb]; try (evaluate; fail).
  - apply eval_stem, IH.
  - pose proof (IH1 t1) as H1; pose proof (IH2 t2) as H2.
    destruct (matchb p1 t1), (matchb p2 t2); cbn [andb]; apply eval_fork; unfold and2; cbn; evaluate.
Qed.

Definition pat_I : pat := PFk (PSm (PSm PLf)) (PSm PLf).
Definition pat_a : pat := PFk (PSm pat_I) (PFk PLf PAny).                       (* S2[I,K1 _] *)
Definition pat_f : pat := PFk (PSm (PFk PLf (PSm (PSm pat_a)))) (PSm PLf).      (* pairv _ *)
Definition pat_af : pat := PFk pat_a pat_f.

Ltac destr_match := repeat match goal with
  | H : context [match ?t with _ => _ end] |- _ => destruct t; cbn in H; try discriminate H end.

Lemma pat_a_sound : forall a, matchb pat_a a = true -> a = 'S2['I,'K1 (rc_fn a)].
Proof. intros a H; cbn in H; destr_match; reflexivity. Qed.

Lemma pat_f_sound : forall f, matchb pat_f f = true -> f = pairv (rs_fn f).
Proof. intros f H; cbn in H; destr_match; reflexivity. Qed.

Lemma pat_af_iff : forall a f, matchb pat_af (Fk a f) = true <-> exists c s, a = 'S2['I,'K1 c] /\ f = pairv s.
Proof.
  intros a f; split.
  - intros H; cbn [matchb pat_af] in H; apply andb_prop in H as [Ha Hf].
    exists (rc_fn a), (rs_fn f); split; [apply pat_a_sound|apply pat_f_sound]; assumption.
  - intros [c [s [-> ->]]]; reflexivity.
Qed.

Definition shape_chk : Combination := Eval cbv in chkc pat_af.

Lemma shape_spec : forall t, shape_chk @ t ==> (if matchb pat_af t then 'K else 'KI).
Proof. exact (chk_spec pat_af). Qed.

(** ** The program *)

Definition wait3T (M N x y : Term) : Term := ''S2[''S2[''S2[''S2[''K1 M, ''K1 N], ''K1 x], ''K1 y], ''I].

(** Delayed pair rule: [pairapp rec c s z = rec (c s)]. *)
Definition pairapp : Combination := Eval cbv in to_tree
  (star "rec" (star "c" (star "s" (star "z" (Ref "rec" @@ (Ref "c" @@ Ref "s")))))).

Definition pcase : Combination := Eval cbn -[shape_chk pairapp rc rs] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (op shape_chk @@ (Val Lf @@ Ref "a" @@ Ref "f")
       @@ wait3T (Val pairapp) (Ref "rec") (op rc @@ Ref "a") (op rs @@ Ref "f")
       @@ (''K @@ mkS (''K @@ Ref "a") (Ref "f")) @@ Ref "z"))))).

Definition idcase5 : Combination := Eval cbn -[equal recapp pcase] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (op equal @@ Ref "f" @@ Val 'I @@ ''wait2[Val recapp, Ref "rec", Ref "a"]
       @@ (op pcase @@ Ref "rec" @@ Ref "a" @@ Ref "f") @@ Ref "z"))))).

Definition k1case5 : Combination := Eval cbn -[get_k1 idcase5 rule1] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (''triage[op idcase5 @@ Ref "rec" @@ Ref "a" @@ Ref "f",
              star "b" (op rule1 @@ Ref "a" @@ Ref "b" @@ Ref "f"),
              Val ('K1 ('K1 Lf))] @@ (op get_k1 @@ Ref "f") @@ Ref "z"))))).

Definition simp5 : Combination := Eval cbn -[get_k1 k1case5] in to_tree
  (star "rec" (star "g" (star "f"
    (''triage[''K @@ mkS (Ref "g") (Ref "f"),
              star "a" (op k1case5 @@ Ref "rec" @@ Ref "a" @@ Ref "f"),
              Val ('K1 ('K1 Lf))] @@ (op get_k1 @@ Ref "g") @@ Val Lf)))).

Definition simp25 : Combination := Eval cbn -[simp5] in to_tree
  (star "rec" (star "g" (star "y" (op simp5 @@ Ref "rec" @@ (Ref "rec" @@ Ref "g") @@ (Ref "rec" @@ Ref "y"))))).

Definition mixb2 : Combination := Eval cbn -[simp25 tri2] in to_tree
  (star "rec" (star "v"
    (''triage[Val Lf,
              star "u" (Val Lf @@ Ref "u"),
              star "x" (star "y"
                (''triage[''K @@ Ref "y",
                          star "g" (op simp25 @@ Ref "rec" @@ Ref "g" @@ Ref "y"),
                          star "f0" (star "f1" (op tri2 @@ Ref "rec" @@ Ref "f0" @@ Ref "f1" @@ Ref "y"))]
                   @@ Ref "x"))]
       @@ Ref "v"))).

Definition mix2 : Combination := Z mixb2.

Theorem mix2_concrete : concreteb mix2 = true. Proof. vm_compute; reflexivity. Qed.

(** ** The specification *)

Inductive MIX2 : Combination -> Combination -> Prop :=
| M2_leaf : MIX2 Lf Lf
| M2_stem : forall u, MIX2 (Sm u) (Sm u)
| M2_k1 : forall y, MIX2 (Fk Lf y) (Fk Lf y)
| M2_tri : forall f0 f1 y f1' y', MIX2 f1 f1' -> MIX2 y y' -> MIX2 ('triage[f0,f1,y]) ('triage[f0,f1',y'])
| M2_S : forall g f g' f' w, MIX2 g g' -> MIX2 f f' -> SIMP2 g' f' w -> MIX2 ('S2[g,f]) w
with SIMP2 : Combination -> Combination -> Combination -> Prop :=
| S2_no : forall g f, k1_of g = Lf -> SIMP2 g f ('S2[g,f])
| S2_redex : forall a b c, a <> self_apply -> a @ b ==> c -> SIMP2 ('K1 a) ('K1 b) ('K1 c)
| S2_fix : forall b, SIMP2 ('K1 self_apply) ('K1 b) ('S2['K1 self_apply, 'K1 b])
| S2_eta : forall a a', MIX2 a a' -> SIMP2 ('K1 a) 'I a'
| S2_pair : forall c s d w, c @ s ==> d -> MIX2 d w -> SIMP2 ('K1 ('S2['I,'K1 c])) (pairv s) w
| S2_other : forall a f, k1_of f = Lf -> f <> 'I ->
    (forall c s, a = 'S2['I,'K1 c] -> f <> pairv s) -> SIMP2 ('K1 a) f ('S2['K1 a, f]).

Scheme MIX2_ind2 := Induction for MIX2 Sort Prop
with SIMP2_ind2 := Induction for SIMP2 Sort Prop.

(** The four [SIMP2] cases on [K1 a] are disjoint: [pairv s] is neither a
    [K1] nor [I]. *)
Lemma pairv_not_k1 : forall s, k1_of (pairv s) = Lf. Proof. reflexivity. Qed.
Lemma pairv_not_I : forall s, pairv s <> 'I. Proof. discriminate. Qed.

(** ** Every rewrite preserves every application *)

Lemma s2_inv : forall g f x v, 'S2[g,f] @ x ==> v -> exists p q, g @ x ==> p /\ f @ x ==> q /\ p @ q ==> v.
Proof. intros g f x v H; inv_out H; apply eval_pair_inv; assumption. Qed.

Lemma pair_rule_apps : forall c s d x v, c @ s ==> d ->
  ('S2['K1 ('S2['I,'K1 c]), pairv s] @ x ==> v <-> d @ x ==> v).
Proof.
  intros c s d x v Hd; split; intros H.
  - destruct (s2_inv _ _ _ _ H) as [p1 [q1 [Hp1 [Hq1 H1]]]]; inv_out Hp1.
    pose proof (eval_deterministic _ _ Hq1 _ (pairv_apply s x)) as ->.
    destruct (s2_inv _ _ _ _ H1) as [p2 [q2 [Hp2 [Hq2 H2]]]]; inv_out Hq2.
    pose proof (eval_deterministic _ _ Hp2 _ (I_eval _)) as ->.
    destruct (s2_inv _ _ _ _ H2) as [p3 [q3 [Hp3 [Hq3 H3]]]]; inv_out Hq3.
    destruct (s2_inv _ _ _ _ Hp3) as [p4 [q4 [Hp4 [Hq4 H4]]]]; inv_out Hq4.
    pose proof (eval_deterministic _ _ Hp4 _ (I_eval _)) as ->.
    pose proof (eval_deterministic _ _ H4 _ Hd) as ->; exact H3.
  - apply eval_s; eapply eval_appl; [apply eval_k|].
    eapply eval_appr; [apply pairv_apply|].
    apply eval_s; eapply eval_appl; [apply I_eval|].
    eapply eval_appr; [apply eval_k|].
    apply pair_apply; eapply eval_appl; [exact Hd|exact H].
Qed.

Theorem mix2_ext : forall v w, MIX2 v w -> same_apps v w.
Proof.
  apply (MIX2_ind2 (fun v w _ => same_apps v w) (fun g f w _ => same_apps ('S2[g,f]) w)).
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
  - intros c s d w Hd _ Hw x v. rewrite (pair_rule_apps c s d x v Hd). apply Hw.
  - intros a f _ _ _ d x; tauto.
Qed.

(** ** mix2 computes its specification *)

Lemma wait3_eval : forall M N x y z v, M @ N @r x @r y @r z ==> v -> 'wait3[M, N, x, y] @ z ==> v.
Proof.
  intros M N x y z v H.
  destruct (appl_inv _ _ _ _ H) as [w3 [H3 Hz]].
  destruct (appl_inv _ _ _ _ H3) as [w2 [H2 Hy]].
  destruct (appl_inv _ _ _ _ H2) as [w1 [H1 Hx]].
  apply eval_s. eapply eval_appl; [|eapply eval_appr; [apply I_eval|exact Hz]].
  apply eval_s. eapply eval_appl; [|eapply eval_appr; [apply eval_k|exact Hy]].
  apply eval_s. eapply eval_appl; [|eapply eval_appr; [apply eval_k|exact Hx]].
  apply eval_s. eapply eval_appl; [apply eval_k|eapply eval_appr; [apply eval_k|exact H1]].
Qed.

Lemma pairapp_eval : forall r c s z d w, c @ s ==> d -> r @ d ==> w -> 'wait3[pairapp, r, c, s] @ z ==> w.
Proof. intros; apply wait3_eval; unfold pairapp; ev2. Qed.

Local Opaque equal get_k1 recapp k1app self_apply pairapp rc rs pair_comb shape_chk.

Lemma pcase_val_pair : forall r c s, pcase @ r @r ('S2['I,'K1 c]) @r pairv s ==> 'wait3[pairapp, r, c, s].
Proof.
  intros r c s; unfold pcase.
  pose proof (rc_spec ('S2['I,'K1 c])) as Hc; rewrite rc_uncurry in Hc.
  pose proof (rs_spec (pairv s)) as Hs; rewrite rs_pairv in Hs.
  assert (Hm : matchb pat_af (Fk ('S2['I,'K1 c]) (pairv s)) = true) by (apply pat_af_iff; eauto).
  pose proof (shape_spec (Fk ('S2['I,'K1 c]) (pairv s))) as He; rewrite Hm in He. ev2.
Qed.

Lemma pcase_val_other : forall r a f, (forall c s, a = 'S2['I,'K1 c] -> f <> pairv s) ->
  pcase @ r @r a @r f ==> ('K1 ('S2['K1 a, f])).
Proof.
  intros r a f Hn; unfold pcase.
  pose proof (rc_spec a) as Hc; pose proof (rs_spec f) as Hs.
  assert (Hm : matchb pat_af (Fk a f) = false).
  { destruct (matchb pat_af (Fk a f)) eqn:E; [|reflexivity].
    apply pat_af_iff in E as [c [s' [Ea Ef]]]; destruct (Hn _ _ Ea Ef). }
  pose proof (shape_spec (Fk a f)) as He; rewrite Hm in He. ev2.
Qed.

Lemma pcase_total : forall r a f, exists P, pcase @ r @r a @r f ==> P.
Proof.
  intros r a f.
  destruct (combination_eq_dec a ('S2['I,'K1 (rc_fn a)])) as [Ea|Ea];
  [destruct (combination_eq_dec f (pairv (rs_fn f))) as [Ef|Ef]|].
  - rewrite Ea, Ef; eexists; apply pcase_val_pair.
  - eexists; apply pcase_val_other. intros c s -> ->; apply Ef; reflexivity.
  - eexists; apply pcase_val_other. intros c s -> _; apply Ea; reflexivity.
Qed.

Lemma pcase_partial : forall r, exists p, pcase @ r ==> p.
Proof. intros r; unfold pcase; eexists; ev2. Qed.

Local Opaque pcase.

Lemma idcase5_val_I : forall r a, idcase5 @ r @r a @r 'I ==> 'wait2[recapp, r, a].
Proof.
  intros r a; unfold idcase5. pose proof (equal_eq 'I) as He.
  destruct (pcase_total r a 'I) as [P HP]. splitapp. ev2.
Qed.

Lemma idcase5_val_other : forall r a f P, f <> 'I -> pcase @ r @r a @r f ==> P -> idcase5 @ r @r a @r f ==> P.
Proof.
  intros r a f P Hf HP; unfold idcase5. pose proof (equal_neq _ _ Hf) as He. splitapp. ev2.
Qed.

Lemma idcase5_partial : forall r, exists p, idcase5 @ r ==> p.
Proof. intros r; unfold idcase5; destruct (pcase_partial r) as [q Hq]; eexists; ev2. Qed.

Local Opaque idcase5 rule1.

Lemma k1case5_val_k1 : forall r a b P, rule1 @ a @r b @r ('K1 b) ==> P -> k1case5 @ r @r a @r ('K1 b) ==> P.
Proof.
  intros r a b P H; unfold k1case5. pose proof (get_k1_spec ('K1 b)) as Hg; cbn [k1_of] in Hg.
  assert (Hn : forall c s, a = 'S2['I,'K1 c] -> 'K1 b <> pairv s) by discriminate.
  pose proof (idcase5_val_other r a _ _ (K1_not_I b) (pcase_val_other r a _ Hn)) as Hi. splitapp. ev2.
Qed.

Lemma k1case5_val_other : forall r a f P, k1_of f = Lf -> idcase5 @ r @r a @r f ==> P -> k1case5 @ r @r a @r f ==> P.
Proof.
  intros r a f P Hk H; unfold k1case5. pose proof (get_k1_spec f) as Hg; rewrite Hk in Hg.
  destruct (rule1_partial a) as [q Hq]. splitapp. ev2.
Qed.

Lemma k1case5_partial : forall r, exists p, k1case5 @ r ==> p.
Proof. intros r; unfold k1case5; destruct (idcase5_partial r) as [q Hq]; eexists; ev2. Qed.

Local Opaque k1case5.

Lemma simp5_no : forall r g f, k1_of g = Lf -> simp5 @ r @r g @r f ==> 'S2[g,f].
Proof.
  intros r g f Hk; unfold simp5. pose proof (get_k1_spec g) as Hg; rewrite Hk in Hg.
  destruct (k1case5_partial r) as [q Hq]. ev2.
Qed.

Lemma simp5_k1 : forall r a f P w, k1case5 @ r @r a @r f ==> P -> P @ Lf ==> w -> simp5 @ r @r ('K1 a) @r f ==> w.
Proof.
  intros r a f P w H1 H2; unfold simp5. pose proof (get_k1_spec ('K1 a)) as Hg; cbn [k1_of] in Hg.
  destruct (k1case5_partial r) as [q Hq]. splitapp. ev2.
Qed.

Lemma simp5_partial : forall r, exists p, simp5 @ r ==> p.
Proof. intros r; unfold simp5; destruct (k1case5_partial r) as [q Hq]; eexists; ev2. Qed.

Local Opaque simp5.

Lemma mix2_unfold : forall v w, mixb2 @ mix2 @r v ==> w -> mix2 @ v ==> w.
Proof. intros; apply Z_unfold; assumption. Qed.

Lemma simp25_eval : forall g y g' y' w, mix2 @ g ==> g' -> mix2 @ y ==> y' -> simp5 @ mix2 @r g' @r y' ==> w ->
  simp25 @ mix2 @r g @r y ==> w.
Proof. intros; unfold simp25; destruct (simp5_partial mix2) as [q Hq]; splitapp; ev2. Qed.

Lemma tri2_eval5 : forall f0 f1 y f1' y', mix2 @ f1 ==> f1' -> mix2 @ y ==> y' ->
  tri2 @ mix2 @r f0 @r f1 @r y ==> 'triage[f0, f1', y'].
Proof. intros; unfold tri2; ev2. Qed.

Lemma simp25_partial : forall r, exists p, simp25 @ r ==> p.
Proof. intros r; unfold simp25; destruct (simp5_partial r) as [q Hq]; eexists; ev2. Qed.

Local Opaque simp25 tri2 mix2.

Ltac mixpart5 := destruct (simp25_partial mix2) as [q1 Hq1]; destruct (tri2_partial mix2) as [q2 Hq2].

Lemma mix2_leaf : mix2 @ Lf ==> Lf.
Proof. apply mix2_unfold; unfold mixb2; mixpart5; ev2. Qed.

Lemma mix2_stem : forall u, mix2 @ Sm u ==> Sm u.
Proof. intros; apply mix2_unfold; unfold mixb2; mixpart5; ev2. Qed.

Lemma mix2_k1 : forall y, mix2 @ ('K1 y) ==> ('K1 y).
Proof. intros; apply mix2_unfold; unfold mixb2; mixpart5; ev2. Qed.

Lemma mix2_S : forall g f w, simp25 @ mix2 @r g @r f ==> w -> mix2 @ 'S2[g,f] ==> w.
Proof. intros g f w H; apply mix2_unfold; unfold mixb2; mixpart5. splitapp; ev2. Qed.

Lemma mix2_tri : forall f0 f1 y w, tri2 @ mix2 @r f0 @r f1 @r y ==> w -> mix2 @ 'triage[f0,f1,y] ==> w.
Proof.
  intros f0 f1 y w H; apply mix2_unfold; unfold mixb2; mixpart5.
  destruct (tri2_partial2 mix2 f0) as [q3 Hq3]. splitapp; ev2.
Qed.

Theorem mix2_complete : forall v w, MIX2 v w -> mix2 @ v ==> w.
Proof.
  apply (MIX2_ind2 (fun v w _ => mix2 @ v ==> w) (fun g f w _ => simp5 @ mix2 @r g @r f ==> w)).
  - apply mix2_leaf.
  - apply mix2_stem.
  - apply mix2_k1.
  - intros f0 f1 y f1' y' _ H1 _ H2; apply mix2_tri, tri2_eval5; assumption.
  - intros g f g' f' w _ Hg _ Hf _ Hs; apply mix2_S; eapply simp25_eval; eassumption.
  - intros g f Hk; apply simp5_no, Hk.
  - intros a b c Ha Hab; eapply simp5_k1; [apply k1case5_val_k1, rule1_val_redex, Ha|apply k1app_eval, Hab].
  - intros b; eapply simp5_k1; [apply k1case5_val_k1, rule1_val_fix|apply eval_k].
  - intros a a' _ Ha; eapply simp5_k1;
      [apply k1case5_val_other; [reflexivity|apply idcase5_val_I]|apply recapp_eval, Ha].
  - intros c s d w Hd _ Hw; eapply simp5_k1;
      [apply k1case5_val_other; [apply pairv_not_k1|apply idcase5_val_other; [apply pairv_not_I|apply pcase_val_pair]]
      |eapply pairapp_eval; eassumption].
  - intros a f Hk Hf Hn; eapply simp5_k1;
      [apply k1case5_val_other; [exact Hk|apply idcase5_val_other; [exact Hf|apply pcase_val_other, Hn]]|apply eval_k].
Qed.

Corollary mix2_correct : forall v w, MIX2 v w -> mix2 @ v ==> w /\ same_apps v w.
Proof. intros v w H; split; [apply mix2_complete|apply mix2_ext]; exact H. Qed.
