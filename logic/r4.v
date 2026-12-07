(** * r4 (2026-12-02): the prover as a program with fuel, proved to answer
    tt only when the specification SE holds. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness booleans department functions.
From Meta Require m19.
From Reflect Require Import r1 r2 r3.
Open Scope string_scope.

Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.

(** ** Builders *)
Definition p_mkrec : Combination := Eval cbn -[m19.natrec] in to_tree (star "u" (star "s" (mkrec_t (Ref "u") (Ref "s")))).
Lemma p_mkrec_inv : forall u s r, p_mkrec @ u @r s ==> r -> r = rec u s.
Proof. intros u s r H. unfold p_mkrec in H. crunch; crunch; crunch; detx; reflexivity. Qed.

(** ** norm_p computes norm *)
Local Opaque equal.
(** Case analysis on a comparison equal @ x @ y found in the context. *)
Ltac eqc := match goal with H : eval (Fk (Sm equal) (Sm ?x)) ?e, H' : eval (Fk (Sm ?e) (Sm ?y)) _ |- _ =>
  let He := fresh "He" in let Hne := fresh "Hne" in
  destruct (combination_eq_dec x y) as [E1|Hne];
  [rewrite E1 in *; pose proof (equal_eq y) as He | pose proof (equal_neq x y Hne) as He];
  apply appl_inv in He; let q := fresh "q" in let Hq := fresh "Hq" in let Hq' := fresh "Hq'" in
  destruct He as [q [Hq Hq']]; detx; try clear H end.
Lemma norm_p_inv : forall e v, norm_p @ e ==> v -> v = norm e.
Proof.
  intros e v H. unfold norm_p in H.
  destruct e as [|x|x i].
  - crunch; crunch; detx; reflexivity.
  - crunch; crunch; detx; reflexivity.
  - destruct x as [|y|x1 x2].
    + crunch; crunch; crunch; detx; reflexivity.
    + destruct y as [|z|l a].
      * crunch; crunch; crunch; crunch; detx; reflexivity.
      * crunch; crunch; crunch; crunch; detx; reflexivity.
      * destruct l as [|l'|l1 l2].
        -- crunch; crunch; crunch; crunch.
           all: repeat (eqc; repeat (crunch; detx)).
           all: cbn [norm]; rewrite ?ceq_dec_eq.
           all: repeat (destruct (combination_eq_dec _ _); try congruence).
        -- crunch; crunch; crunch; crunch; crunch; detx; reflexivity.
        -- crunch; crunch; crunch; crunch; crunch; detx; reflexivity.
    + crunch; crunch; crunch; detx; reflexivity.
Qed.

(** ** The step builders *)
Definition p_stepL : Combination := Eval cbn -[m19.sucp] in to_tree (star "a" (Fkt (Smt (Fkt (Val Lf) (Ref "a"))) (Val m19.sucp))).
Lemma p_stepL_inv : forall a r, p_stepL @ a ==> r -> r = 'S2['K1 a, m19.sucp].
Proof. intros a r H. unfold p_stepL in H. crunch; crunch; crunch; detx; reflexivity. Qed.
Definition p_stepR : Combination := Eval vm_compute in to_tree (star "s" (star "a" (Fkt (Smt (Ref "s")) (Ref "a")))).
Lemma p_stepR_inv : forall s a r, p_stepR @ s @r a ==> r -> r = 'S2[s, a].
Proof. intros s a r H. unfold p_stepR in H. crunch; crunch; crunch; detx; reflexivity. Qed.

(** ** p3: base check, then the recursive call *)
Definition p3 : Combination := Eval cbn -[equal p_stepL p_stepR zero ff] in to_tree
  (star "self" (star "m" (star "a" (star "s" (star "u"
    (ifz ["self"; "m"; "a"; "s"] (op equal @@ (Ref "a" @@ Val zero) @@ Ref "u")
       (Ref "self" @@ Ref "m" @@ (op p_stepL @@ Ref "a") @@ (op p_stepR @@ Ref "s" @@ Ref "a"))
       (Val ff))))))).
Local Opaque p_stepL p_stepR.
Lemma p3_inv : forall self m a s u w, p3 @ self @r m @r a @r s @r u ==> w ->
  w = ff \/ (a @ zero ==> u /\ self @ m @r 'S2['K1 a, m19.sucp] @r 'S2[s, a] ==> w).
Proof.
  intros self m a s u w H. unfold p3 in H. crunch; crunch; crunch; crunch; crunch; detx.
  all: repeat (eqc; repeat (crunch; detx)).
  all: try (left; reflexivity).
  all: right; split; [eassumption|].
  all: match goal with Hs : p_stepL @ _ ==> _ |- _ => apply p_stepL_inv in Hs; subst end.
  all: match goal with H1 : p_stepR @ ?s ==> ?f, H2 : ?f @ ?a ==> ?r |- _ =>
         assert (HR : p_stepR @ s @r a ==> r) by (eapply eval_appl; [exact H1|exact H2]) end.
  all: apply p_stepR_inv in HR; subst.
  all: eapply eval_appl; [eapply eval_appl; eassumption|eassumption].
Qed.


(** ** p2: is b of the form rec u s?  then p3 *)
Definition p2 : Combination := Eval cbn -[equal p_mkrec p3 lft rgt ff] in to_tree
  (star "self" (star "m" (star "a" (star "b"
    ((star "u" (star "s"
        (ifz ["self"; "m"; "a"; "u"; "s"] (op equal @@ Ref "b" @@ (op p_mkrec @@ Ref "u" @@ Ref "s"))
           (op p3 @@ Ref "self" @@ Ref "m" @@ Ref "a" @@ Ref "s" @@ Ref "u")
           (Val ff))))
     @@ (op rgt @@ (op rgt @@ (op lft @@ (op lft @@ (op lft @@ (op lft @@ Ref "b"))))))
     @@ (op rgt @@ (op rgt @@ (op lft @@ (op lft @@ Ref "b"))))))))).
Local Opaque p_mkrec p3 lft rgt.
Lemma p2_inv : forall self m a b w, p2 @ self @r m @r a @r b ==> w ->
  w = ff \/ exists u s, b = rec u s /\ p3 @ self @r m @r a @r s @r u ==> w.
Proof.
  intros self m a b w H. unfold p2 in H. crunch; crunch; crunch; crunch; crunch; detx.
  all: repeat (eqc; repeat (crunch; detx)).
  all: try (left; reflexivity).
  all: right; match goal with H1 : p_mkrec @ ?u ==> ?f, H2 : ?f @ ?s ==> ?r |- _ =>
         assert (HM : p_mkrec @ u @r s ==> r) by (eapply eval_appl; [exact H1|exact H2]);
         apply p_mkrec_inv in HM; exists u, s; split; [exact HM|] end.
  all: repeat (eapply eval_appl; [|eassumption]); eassumption.
Qed.

(** ** p1: equal after normalising, else p2 *)
Definition p1 : Combination := Eval cbn -[equal norm_p p2 tt] in to_tree
  (star "self" (star "m" (star "e1" (star "e2"
    ((star "a" (star "b"
        (ifz ["self"; "m"; "a"; "b"] (op equal @@ Ref "a" @@ Ref "b") (Val tt)
           (op p2 @@ Ref "self" @@ Ref "m" @@ Ref "a" @@ Ref "b"))))
     @@ (op norm_p @@ Ref "e1") @@ (op norm_p @@ Ref "e2")))))).
Local Opaque norm_p p2.
Lemma p1_inv : forall self m e1 e2 w, p1 @ self @r m @r e1 @r e2 ==> w ->
  (norm e1 = norm e2 /\ w = tt) \/ p2 @ self @r m @r norm e1 @r norm e2 ==> w.
Proof.
  intros self m e1 e2 w H. unfold p1 in H. crunch; crunch; crunch; crunch; crunch; detx.
  all: repeat match goal with Hn : norm_p @ _ ==> _ |- _ => apply norm_p_inv in Hn; subst end.
  all: repeat (eqc; repeat (crunch; detx)).
  all: first [left; split; reflexivity | right; repeat (eapply eval_appl; [|eassumption]); eassumption].
Qed.

(** ** The fuelled prover *)
Definition seF_body : Combination := Eval cbn -[p1 ff] in to_tree
  (star "self" (star "k" (star "e1" (star "e2"
    (Ref "k" @@ (Val ff ''* star "m" (op p1 @@ Ref "self" @@ Ref "m" @@ Ref "e1" @@ Ref "e2"))))))).
Definition seF : Combination := Z seF_body.
Local Opaque p1.

Lemma seF_unfold : forall n e1 e2 w, seF @ n @r e1 @r e2 ==> w -> seF_body @ seF @r n @r e1 @r e2 ==> w.
Proof.
  intros n e1 e2 w H.
  destruct (appl_inv _ _ _ _ H) as [p [Hp Hw]]. destruct (app2_inv _ _ _ _ Hp) as [q [Hq Hp']].
  unfold seF in Hq. apply Z_unfold_inv in Hq. change (Z seF_body) with seF in Hq.
  eapply eval_appl; [eapply eval_appl; [exact Hq|exact Hp']|exact Hw].
Qed.

Lemma body_zero : forall self e1 e2 w, seF_body @ self @r zero @r e1 @r e2 ==> w -> w = ff.
Proof. intros self e1 e2 w H. unfold seF_body, zero in H. crunch; crunch; crunch; crunch; detx. Qed.

Lemma body_succ : forall self m e1 e2 w, seF_body @ self @r succ m @r e1 @r e2 ==> w ->
  p1 @ self @r m @r e1 @r e2 ==> w.
Proof.
  intros self m e1 e2 w H. unfold seF_body, succ in H. crunch; crunch; crunch; crunch; crunch; detx.
  repeat (eapply eval_appl; [|eassumption]); eassumption.
Qed.

Lemma tt_ff : tt <> ff. Proof. unfold tt, ff. discriminate. Qed.

(** ** The program implements the specification *)
Theorem seF_SE : forall k e1 e2, seF @ numeral k @r e1 @r e2 ==> tt -> SE e1 e2.
Proof.
  induction k as [|k IH]; intros e1 e2 H; apply seF_unfold in H.
  - apply body_zero in H. exfalso. exact (tt_ff H).
  - cbn [numeral] in H. apply body_succ, p1_inv in H. destruct H as [[E _]|H]; [apply SE_eq, E|].
    apply p2_inv in H. destruct H as [H|[u [s [Eb H]]]]; [exfalso; exact (tt_ff H)|].
    apply p3_inv in H. destruct H as [H|[Hbase H]]; [exfalso; exact (tt_ff H)|].
    exact (SE_rec e1 e2 u s Eb Hbase (IH _ _ H)).
Qed.

(** Soundness of the program, from SE_sound. *)
Theorem seF_sound : forall k e1 e2, seF @ numeral k @r e1 @r e2 ==> tt ->
  forall n w, e2 @ numeral n ==> w -> e1 @ numeral n ==> w.
Proof. intros k e1 e2 H. exact (SE_sound _ _ (seF_SE k e1 e2 H)). Qed.

(** The examples, run on the program. *)
Example seF_plus0 : runp 3000 (seF @ numeral 3 @r 'I @r plus0) = Some tt.
Proof. vm_compute. reflexivity. Qed.
Example seF_plus0_succ : runp 3000 (seF @ numeral 3 @r m19.sucp @r plus0) = Some ff.
Proof. vm_compute. reflexivity. Qed.

(** x + 0 = x, proved by running the program. *)
Theorem plus_zero_by_program : forall n w, plus0 @ numeral n ==> w -> w = numeral n.
Proof.
  intros n w H. pose proof (seF_sound 3 _ _ (runp_sound 3000 _ _ seF_plus0) n w H) as HI.
  exact (eval_deterministic _ _ HI _ (I_eval (numeral n))).
Qed.

Print Assumptions seF_SE.
Print Assumptions plus_zero_by_program.
