(** * r116 (2026-12-04): one generic generator per arity, for every rule of the table.
    The quoted parameter is X = Fk t P: the rule number t = tg n and the rule's
    parameter tuple P.  The template is a single rule node whose premises are
    holes:
        rnode t P c1 c2 = Fk (Sm t) (Fk P (Fk c1 c2))     (= rl n ps c1 c2)
        rule0 : qT (t,P)                          -> Pf4 J   (premises Lf, Lf)
        rule1 : qT (t,P) '* Pf4 J1                -> Pf4 J   (premises hole 0, Lf)
        rule2 : qT (t,P) '* (Pf4 J1 '* Pf4 J2)    -> Pf4 J   (premises hole 0, hole 1)
    The type is exactly the checker's verdict on that node (rule*_exact), so
    J is the rule's conclusion when the checker accepts, and there is no type
    when it refuses.  Soundness and concreteness are r115's, for these three
    templates.  Every rule of the table has p1 = Lf -> p2 = Lf (rule_arity),
    so each rule has the generator matching its number of premises. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require r85.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110 r111 r115.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.

(** ** The rule node and its templates *)
Definition rnode (t P c1 c2 : Combination) : Combination := Fk (Sm t) (Fk P (Fk c1 c2)).
Lemma rnode_rl : forall n ps c1 c2, rnode (tg n) (tup ps) c1 c2 = rl n ps c1 c2.
Proof. reflexivity. Qed.

Definition eX : Combination := eV 0.
Definition ernode (c1 c2 : Combination) : Combination := eFK (eSM (eLO eX)) (eFK (eRO eX) (eFK c1 c2)).
Definition tm_r0 : Combination := ernode eNo eNo.
Definition tm_r1 : Combination := ernode (eH 0) eNo.
Definition tm_r2 : Combination := ernode (eH 0) (eH 1).

Lemma tm_r0_ext : forall t P, extT4 tm_r0 (E0 (Fk t P)) = rnode t P Lf Lf. Proof. reflexivity. Qed.
Lemma tm_r1_ext : forall t P J1, extT4 tm_r1 (E1 (Fk t P) J1) = rnode t P (hole 0) Lf. Proof. reflexivity. Qed.
Lemma tm_r2_ext : forall t P J1 J2, extT4 tm_r2 (E2 (Fk t P) J1 J2) = rnode t P (hole 0) (hole 1).
Proof. reflexivity. Qed.

(** ** What the checker says of the node *)
Lemma chk_rnode : forall H t P c1 c2, chkH H (rnode t P c1 c2) =
  match ruleV4 t P with
  | Fk (Fk p1 p2) J => if premOK p1 (chkH H c1) && premOK p2 (chkH H c2) then J else Lf
  | _ => Lf
  end.
Proof. intros. apply chkH_rule. Qed.

Lemma ruleV4_fork : forall t P p1 p2 J, ruleV4 t P = RJ p1 p2 J -> isFk J = true.
Proof.
  intros t P p1 p2 J H. unfold ruleV4, ruleVt in H. cbv zeta in H.
  destruct (validJ (Ro (instT (nthP t tableT4) P))) eqn:V; [|discriminate].
  rewrite H in V. cbn [Ro RJ] in V. destruct J; [discriminate|discriminate|reflexivity].
Qed.

(** The checker accepts the node exactly when the premises are acceptable. *)
Lemma chk_rnode_ok : forall H t P c1 c2 p1 p2 J, ruleV4 t P = RJ p1 p2 J ->
  premOK p1 (chkH H c1) = true -> premOK p2 (chkH H c2) = true -> chkH H (rnode t P c1 c2) = J.
Proof. intros H t P c1 c2 p1 p2 J E H1 H2. rewrite chk_rnode, E. unfold RJ. rewrite H1, H2. reflexivity. Qed.

(** Every rule of the table: a second premise only with a first. *)
Theorem rule_arity : forall t P p1 p2 J, ruleV4 t P = RJ p1 p2 J -> p1 = Lf -> p2 = Lf.
Proof.
  intros t P p1 p2 J H E1. unfold ruleV4, ruleVt in H. cbv zeta in H.
  destruct (validJ (Ro (instT (nthP t tableT4) P))); [|discriminate].
  destruct (tagN t) as [n|] eqn:Et; [|rewrite (nthP_tag_none _ _ Et) in H; discriminate].
  apply tagN_tg in Et. subst t. rewrite table_spec4 in H. unfold ruleN4, ruleN' in H. subst p1.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
    cbn [Nat.eqb ruleN] in H; unfold RJ in H; try discriminate; injection H; intros; subst; reflexivity.
Qed.

(** ** The generators: names, rows *)
Definition rule0_nm : Combination := Nat.iter 115 Sm Lf.
Definition rule1_nm : Combination := Nat.iter 116 Sm Lf.
Definition rule2_nm : Combination := Nat.iter 117 Sm Lf.
Definition D_rule0 : Combination := D_Q0 tm_r0.
Definition D_rule1 : Combination := D_Q1 tm_r1.
Definition D_rule2 : Combination := D_Q2 tm_r2.
Definition rule0_prf : Combination := 'tagged[CQ0 tm_r0, rule0_nm].
Definition rule1_prf : Combination := 'tagged[CQ1 tm_r1, rule1_nm].
Definition rule2_prf : Combination := 'tagged[CQ2 tm_r2, rule2_nm].

Theorem rules_sound : forall O,
  (forall r D, O @ Fk pf4_nm r @r tp O ==> Sm D -> D = D_Pf4 r) -> (forall r, O @ Fk pf4_nm r @r tp O ==> Sm (D_Pf4 r)) ->
  decl_sound O rule0_nm D_rule0 /\ decl_sound O rule1_nm D_rule1 /\ decl_sound O rule2_nm D_rule2.
Proof.
  intros O HO HA. split; [|split]; [apply (gQ0_decl_sound O HO HA)|apply (gQ1_decl_sound O HO HA)
    |apply (gQ2_decl_sound O HO HA)].
Qed.

(** ** Type theorems, generic over the rule *)
Section RuleTypes.
Variable O : Combination.

(** the type is the checker's verdict on the node, the premises being holes *)
Theorem rule0_exact : O @ rule0_nm @r tp O ==> Sm D_rule0 -> forall t P,
  tp O @ 'label[rule0_nm] @r qT (Fk t P) ==> verdict (chkH Lf (rnode t P Lf Lf)).
Proof. intros Hr t P. rewrite <- tm_r0_ext. exact (gQ0_type O _ _ _ Hr). Qed.
Theorem rule1_exact : O @ rule1_nm @r tp O ==> Sm D_rule1 -> forall t P J1,
  tp O @ 'label[rule1_nm] @r (qT (Fk t P) '* Pf4 J1) ==> verdict (chkH (L1 J1) (rnode t P (hole 0) Lf)).
Proof. intros Hr t P J1. rewrite <- (tm_r1_ext t P J1). exact (gQ1_type O _ _ _ _ Hr). Qed.
Theorem rule2_exact : O @ rule2_nm @r tp O ==> Sm D_rule2 -> forall t P J1 J2,
  tp O @ 'label[rule2_nm] @r (qT (Fk t P) '* (Pf4 J1 '* Pf4 J2)) ==> verdict (chkH (L2 J1 J2) (rnode t P (hole 0) (hole 1))).
Proof. intros Hr t P J1 J2. rewrite <- (tm_r2_ext t P J1 J2). exact (gQ2_type O _ _ _ _ _ Hr). Qed.

Lemma verdict_fork : forall J, isFk J = true -> verdict J = Sm (Pf4 J).
Proof. intros [| |a b] H; [discriminate|discriminate|reflexivity]. Qed.

(** acceptance: the conclusion *)
Theorem rule0_type : O @ rule0_nm @r tp O ==> Sm D_rule0 -> forall t P J, ruleV4 t P = RJ Lf Lf J ->
  tp O @ 'label[rule0_nm] @r qT (Fk t P) ==> Sm (Pf4 J).
Proof.
  intros Hr t P J E. pose proof (rule0_exact Hr t P) as K.
  rewrite (chk_rnode_ok Lf t P Lf Lf Lf Lf J E eq_refl eq_refl), verdict_fork in K by exact (ruleV4_fork _ _ _ _ _ E).
  exact K.
Qed.
Theorem rule1_type : O @ rule1_nm @r tp O ==> Sm D_rule1 -> forall t P p1 J J1, ruleV4 t P = RJ p1 Lf J ->
  premOK p1 J1 = true -> tp O @ 'label[rule1_nm] @r (qT (Fk t P) '* Pf4 J1) ==> Sm (Pf4 J).
Proof.
  intros Hr t P p1 J J1 E H1. pose proof (rule1_exact Hr t P J1) as K.
  rewrite (chk_rnode_ok (L1 J1) t P (hole 0) Lf p1 Lf J E H1 eq_refl), verdict_fork in K
    by exact (ruleV4_fork _ _ _ _ _ E).
  exact K.
Qed.
Theorem rule2_type : O @ rule2_nm @r tp O ==> Sm D_rule2 -> forall t P p1 p2 J J1 J2, ruleV4 t P = RJ p1 p2 J ->
  premOK p1 J1 = true -> premOK p2 J2 = true ->
  tp O @ 'label[rule2_nm] @r (qT (Fk t P) '* (Pf4 J1 '* Pf4 J2)) ==> Sm (Pf4 J).
Proof.
  intros Hr t P p1 p2 J J1 J2 E H1 H2. pose proof (rule2_exact Hr t P J1 J2) as K.
  rewrite (chk_rnode_ok (L2 J1 J2) t P (hole 0) (hole 1) p1 p2 J E H1 H2), verdict_fork in K
    by exact (ruleV4_fork _ _ _ _ _ E).
  exact K.
Qed.

(** refusal: no type when the checker refuses the node *)
Theorem rule0_refuses : O @ rule0_nm @r tp O ==> Sm D_rule0 -> forall t P,
  isFk (chkH Lf (rnode t P Lf Lf)) = false -> tp O @ 'label[rule0_nm] @r qT (Fk t P) ==> Lf.
Proof. intros Hr t P Hf. pose proof (rule0_exact Hr t P) as K. destruct (chkH _ _); [exact K|exact K|discriminate]. Qed.
Theorem rule1_refuses : O @ rule1_nm @r tp O ==> Sm D_rule1 -> forall t P J1,
  isFk (chkH (L1 J1) (rnode t P (hole 0) Lf)) = false -> tp O @ 'label[rule1_nm] @r (qT (Fk t P) '* Pf4 J1) ==> Lf.
Proof. intros Hr t P J1 Hf. pose proof (rule1_exact Hr t P J1) as K. destruct (chkH _ _); [exact K|exact K|discriminate]. Qed.
Theorem rule2_refuses : O @ rule2_nm @r tp O ==> Sm D_rule2 -> forall t P J1 J2,
  isFk (chkH (L2 J1 J2) (rnode t P (hole 0) (hole 1))) = false ->
  tp O @ 'label[rule2_nm] @r (qT (Fk t P) '* (Pf4 J1 '* Pf4 J2)) ==> Lf.
Proof.
  intros Hr t P J1 J2 Hf. pose proof (rule2_exact Hr t P J1 J2) as K. destruct (chkH _ _); [exact K|exact K|discriminate].
Qed.

(** two common refusals: no such rule, a premise that does not match *)
Lemma no_rule_refused : forall H t P c1 c2, ruleV4 t P = Lf -> chkH H (rnode t P c1 c2) = Lf.
Proof. intros H t P c1 c2 E. rewrite chk_rnode, E. reflexivity. Qed.
Lemma premise1_refused : forall H t P c1 c2 p1 p2 J, ruleV4 t P = RJ p1 p2 J ->
  premOK p1 (chkH H c1) = false -> chkH H (rnode t P c1 c2) = Lf.
Proof. intros H t P c1 c2 p1 p2 J E H1. rewrite chk_rnode, E. unfold RJ. rewrite H1. reflexivity. Qed.
Lemma premise2_refused : forall H t P c1 c2 p1 p2 J, ruleV4 t P = RJ p1 p2 J ->
  premOK p2 (chkH H c2) = false -> chkH H (rnode t P c1 c2) = Lf.
Proof. intros H t P c1 c2 p1 p2 J E H2. rewrite chk_rnode, E. unfold RJ. rewrite H2, andb_false_r. reflexivity. Qed.
End RuleTypes.

(** ** Evaluation of the generators *)
Lemma rule0_eval : forall t P,
  rule0_prf @ qT (Fk t P) ==> 'tagged['K1 (subQ Lf (rnode t P Lf Lf)), Fk pf4_nm (qT (chkH Lf (rnode t P Lf Lf)))].
Proof. intros t P. rewrite <- tm_r0_ext. apply tagged_eval_CQ0. Qed.
Lemma rule1_eval : forall t P x r,
  rule1_prf @ (qT (Fk t P) '* 'tagged['K1 x, Fk pf4_nm r])
    ==> 'tagged['K1 (subQ (Fk x Lf) (rnode t P (hole 0) Lf)),
                 Fk pf4_nm (qT (chkH (L1 (dqT r)) (rnode t P (hole 0) Lf)))].
Proof. intros t P x r. rewrite <- (tm_r1_ext t P (dqT r)). apply tagged_eval_CQ1. Qed.
Lemma rule2_eval : forall t P x1 r1 x2 r2,
  rule2_prf @ (qT (Fk t P) '* ('tagged['K1 x1, Fk pf4_nm r1] '* 'tagged['K1 x2, Fk pf4_nm r2]))
    ==> 'tagged['K1 (subQ (Fk x1 (Fk x2 Lf)) (rnode t P (hole 0) (hole 1))),
                 Fk pf4_nm (qT (chkH (L2 (dqT r1) (dqT r2)) (rnode t P (hole 0) (hole 1))))].
Proof. intros t P x1 r1 x2 r2. rewrite <- (tm_r2_ext t P (dqT r1) (dqT r2)). apply tagged_eval_CQ2. Qed.

(** the generators are values of their labels, at any O with the row *)
Lemma tagged_gen_typed : forall O C E nm, concreteb nm = true -> concreteb C = true ->
  O @ nm @r tp O ==> Sm (guard1 C '* E) -> infer O @ 'tagged[C, nm] ==> Sm ('label[nm]).
Proof.
  intros O C E nm Hn Hc Hr. apply (infer_tag O C nm C (guard1 C '* E)); [apply concrete_is_self_typed, Hc|exact Hr|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec C C) as G. destruct (combination_eq_dec C C); [exact G|contradiction].
Qed.
Lemma rule0_typed : forall O, O @ rule0_nm @r tp O ==> Sm D_rule0 -> infer O @ rule0_prf ==> Sm ('label[rule0_nm]).
Proof. intros O Hr. exact (tagged_gen_typed O (CQ0 tm_r0) (geQ0 tm_r0) rule0_nm eq_refl (CQ0_concrete tm_r0) Hr). Qed.
Lemma rule1_typed : forall O, O @ rule1_nm @r tp O ==> Sm D_rule1 -> infer O @ rule1_prf ==> Sm ('label[rule1_nm]).
Proof. intros O Hr. exact (tagged_gen_typed O (CQ1 tm_r1) (geQ1 tm_r1) rule1_nm eq_refl (CQ1_concrete tm_r1) Hr). Qed.
Lemma rule2_typed : forall O, O @ rule2_nm @r tp O ==> Sm D_rule2 -> infer O @ rule2_prf ==> Sm ('label[rule2_nm]).
Proof. intros O Hr. exact (tagged_gen_typed O (CQ2 tm_r2) (geQ2 tm_r2) rule2_nm eq_refl (CQ2_concrete tm_r2) Hr). Qed.

From Stdlib Require Import NArith.
Eval vm_compute in [r99.nsize tm_r0; r99.nsize tm_r1; r99.nsize tm_r2; r99.nsize (CQ0 tm_r0); r99.nsize (CQ1 tm_r1);
  r99.nsize (CQ2 tm_r2); r99.nsize (geQ2 tm_r2)].

Definition r116_results := (tm_r0_ext, tm_r1_ext, tm_r2_ext, chk_rnode_ok, ruleV4_fork, rule_arity, rules_sound,
  rule0_exact, rule1_exact, rule2_exact, rule0_type, rule1_type, rule2_type, rule0_refuses, rule1_refuses,
  rule2_refuses, no_rule_refused, premise1_refused, premise2_refused, rule0_eval, rule1_eval, rule2_eval,
  rule0_typed, rule1_typed, rule2_typed).
Print Assumptions r116_results.
