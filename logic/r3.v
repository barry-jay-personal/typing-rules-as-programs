(** * r3 (2026-12-02): the specification of semantic_equal as a relation,
    without fuel, and its soundness.  The program of r2 is to be proved to
    derive SE whenever it answers tt. *)
From Stdlib Require Import String List Bool Arith Lia.
From BigStep Require Import tree typing soundness booleans department.
From Meta Require m19.
From Reflect Require Import r1.

Inductive SE : Combination -> Combination -> Prop :=
| SE_eq : forall e1 e2, norm e1 = norm e2 -> SE e1 e2
| SE_rec : forall e1 e2 u s, norm e2 = rec u s -> norm e1 @ zero ==> u ->
    SE ('S2['K1 (norm e1), m19.sucp]) ('S2[s, norm e1]) -> SE e1 e2.

Theorem SE_sound : forall e1 e2, SE e1 e2 -> forall k w, e2 @ numeral k ==> w -> e1 @ numeral k ==> w.
Proof.
  intros e1 e2 H; induction H as [e1 e2 E|e1 e2 u s Eb Hbase Hstep IH]; intros k w Hw;
    apply (proj1 (norm_iff e1 _ _)); apply (proj2 (norm_iff e2 _ _)) in Hw.
  - rewrite E. exact Hw.
  - set (a := norm e1) in *. rewrite Eb in Hw. apply rec_inv in Hw. clearbody a.
    revert w Hw. induction k as [|k IHk]; intros w Hw.
    + cbn [numeral] in *. pose proof (m19.natrec_zero_inv _ _ _ Hw) as ->. exact Hbase.
    + cbn [numeral] in Hw |- *. destruct (m19.natrec_succ_inv _ _ _ _ Hw) as [acc [p [Hacc [Hp Hpw]]]].
      pose proof (IHk acc Hacc) as Ha.
      assert (Hr : 'S2[s, a] @ numeral k ==> w) by (eapply S2_fwd; eassumption).
      pose proof (IH k w Hr) as Hl.
      destruct (S2_inv _ _ _ _ Hl) as [p1 [q1 [Hp1 [Hq1 Hpq1]]]]. det Hp1 (eval_k a (numeral k)).
      det Hq1 (m19.sucp_eval (numeral k)). exact Hpq1.
Qed.

(** The fuelled prover of r1 derives SE. *)
Lemma semantic_equal_SE : forall fuel e1 e2, semantic_equal fuel e1 e2 = true -> SE e1 e2.
Proof.
  induction fuel as [|n IH]; intros e1 e2 H; [discriminate|]. cbn [semantic_equal] in H.
  destruct (ceq (norm e1) (norm e2)) eqn:E; [apply SE_eq, ceq_true, E|].
  destruct (as_rec (norm e2)) as [[u s]|] eqn:Eb; [|discriminate].
  apply andb_true_iff in H as [Hbase Hstep].
  apply (SE_rec e1 e2 u s); [apply as_rec_some, Eb|apply base_ok_sound, Hbase|apply IH, Hstep].
Qed.

Print Assumptions SE_sound.
