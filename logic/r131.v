(** * r131 (2026-12-06): semantic equality at typed arguments.
    Canonical forms: in any ontology that declares Nat (resp. Bool) as the
    companion does, every program of type Nat is a numeral (resp. every
    program of type Bool is tt or ff).  Hence the soundness of the curried
    semantic_equal (r130) holds at every n : Nat and every b : Bool. *)
From Stdlib Require Import Lia.
From BigStep Require Import tree typing booleans department.
From Reflect Require Import r97 r100 r123 r127 r130.

Fixpoint sz (c : Combination) : nat :=
  match c with Lf => 1 | Sm u => S (sz u) | Fk u v => S (sz u + sz v) end.

Section Canonical.
Variable O : Combination.

Lemma nat_canonical_le : O @ nat_nm @r tp O ==> Sm D_nat ->
  forall k v, sz v <= k -> infer O @ v ==> Sm Nat -> exists j, v = numeral j.
Proof.
  intros HN k. induction k as [|k IH]; intros v Hs H.
  - destruct v; cbn in Hs; lia.
  - unfold Nat in H. destruct (no_junk O v nat_nm H) as [f [F [D [-> [Hf [HD HG]]]]]].
    pose proof (eval_deterministic _ _ HD _ HN) as E. injection E as E1; subst D.
    destruct (app2_inv _ _ _ _ HG) as [g [Hg HC]]. unfold D_nat in Hg.
    pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
    destruct (nat_guard_spec _ HC) as [-> | ->].
    + apply (concrete_type_forces O) in Hf; [subst f|reflexivity]. exists 0. reflexivity.
    + destruct (carrier_snd_inv0 O f Nat Hf) as [p [-> Hp]].
      destruct (IH p) as [j ->]; [cbn in Hs; lia|exact Hp|].
      exists (S j). reflexivity.
Qed.

Theorem nat_canonical : O @ nat_nm @r tp O ==> Sm D_nat ->
  forall v, infer O @ v ==> Sm Nat -> exists j, v = numeral j.
Proof. intros HN v. exact (nat_canonical_le HN (sz v) v (le_n _)). Qed.

Theorem bool_canonical : O @ bool_nm @r tp O ==> Sm D_bool ->
  forall v, infer O @ v ==> Sm Bool -> v = tt \/ v = ff.
Proof.
  intros HB v H. unfold Bool in H.
  destruct (no_junk O v bool_nm H) as [f [F [D [-> [Hf [HD HG]]]]]].
  pose proof (eval_deterministic _ _ HD _ HB) as E. injection E as E1; subst D.
  destruct (guard_of_bool _ HG) as [-> | ->];
    apply (concrete_type_forces O) in Hf; try reflexivity; subst f; [left|right]; reflexivity.
Qed.

(** ** Theorem 1: semantic equality at typed arguments *)
Theorem semantic_equal_nat : O @ nat_nm @r tp O ==> Sm D_nat ->
  forall f g, semantic_equalB @ sN @r f @r g ==> booleans.tt ->
  forall n v, infer O @ n ==> Sm Nat -> (f @ n ==> v <-> g @ n ==> v).
Proof.
  intros HN f g H n v Hn. apply (semantic_equalB_sound _ _ _ H).
  destruct (nat_canonical HN n Hn) as [j ->]. cbn. exists j. reflexivity.
Qed.

Theorem semantic_equal_bool : O @ bool_nm @r tp O ==> Sm D_bool ->
  forall f g, semantic_equalB @ sB @r f @r g ==> booleans.tt ->
  forall b v, infer O @ b ==> Sm Bool -> (f @ b ==> v <-> g @ b ==> v).
Proof.
  intros HB f g H b v Hb. apply (semantic_equalB_sound _ _ _ H).
  cbn. exact (bool_canonical HB b Hb).
Qed.
End Canonical.

(** ** In the paper's ontology, which declares Nat and Bool *)
Corollary semantic_equal_nat_PO6 : forall f g, semantic_equalB @ sN @r f @r g ==> booleans.tt ->
  forall n v, infer proof_ontology6 @ n ==> Sm Nat -> (f @ n ==> v <-> g @ n ==> v).
Proof. apply semantic_equal_nat. apply PO6_row. reflexivity. Qed.
Corollary semantic_equal_bool_PO6 : forall f g, semantic_equalB @ sB @r f @r g ==> booleans.tt ->
  forall b v, infer proof_ontology6 @ b ==> Sm Bool -> (f @ b ==> v <-> g @ b ==> v).
Proof. apply semantic_equal_bool. apply PO6_row. reflexivity. Qed.

(** not (not b) = b, by running the program *)
Theorem not_not_by_program : semantic_equalB @ sB @r comp notB notB @r 'I ==> booleans.tt.
Proof. pose proof (semantic_equalB_ok sB (comp notB notB) 'I) as H. rewrite not_not_check in H. exact H. Qed.

Print Assumptions not_not_by_program.
Print Assumptions semantic_equal_nat.
Print Assumptions semantic_equal_nat_PO6.
Print Assumptions semantic_equal_bool_PO6.
Print Assumptions semantic_equal_bool.
