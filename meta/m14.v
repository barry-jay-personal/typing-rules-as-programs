(** * Meta-theory, sixth version (Lock and Unlock, no Conv): the examples (2026-12-01). *)
From Stdlib Require Import String List Bool Arith Lia.
From BigStep Require Import tree typing soundness paper_ontology booleans functions identifiers array_family department.
From Vec Require Import rep.
From Meta Require m1 m2.
From Meta Require Import m13.
Local Notation PO := paper_ontology.
Local Ltac fwd := split2; evaluate2; repeat first [eassumption | progress evaluate2].

Lemma V_base : forall v B, infer PO @ v ==> Sm B -> V v (base B).
Proof.
  intros v; remember (m2.sz v) as s; revert v Heqs; induction s as [s IH] using lt_wf_ind; intros v Es B H.
  apply infer_inv in H; inversion H as [|u U Hu|f n F D Hf HD HG|u1 u2 U1 U2 Ht H1 H2 HL]; subst.
  - apply V_leaf.
  - apply V_stem, (IH (m2.sz u)); [cbn [m2.sz]; lia|reflexivity|exact Hu].
  - eapply V_tag; [|exact HD|exact HG]. apply (IH (m2.sz f)); [cbn [m2.sz]; lia|reflexivity|exact Hf].
  - apply V_fork; [exact Ht| | |exact HL]; [apply (IH (m2.sz u1))|apply (IH (m2.sz u2))]; (cbn [m2.sz]; lia) || reflexivity || assumption.
Qed.

Lemma frz_val : forall v w, has w (TFrz (Sm v)) -> infer PO @ w ==> Sm v.
Proof. intros v w [t [Ht Hw]]; inversion Ht; subst; exact Hw. Qed.

Definition Arrow (A B : Ty) : Ty := TPi A (fun _ => B).

(** The polymorphic identity: forall (X |-> |X| -> |X|). *)
Theorem id_derived : V ('K1 'I) (TAll (fun X => Arrow (TFrz X) (TFrz X))).
Proof.
  apply V_all; intros X w Hw. pose proof (eval_deterministic _ _ Hw _ (eval_k _ _)) as ->.
  apply V_pi; intros b Hb w' Hw'. pose proof (eval_deterministic _ _ Hw' _ (I_eval b)) as ->.
  eapply V_lock; [apply eval_val|apply V_base, frz_val, Hb].
Qed.

(** Leibniz equality, the terms x and y kept as data: forall (P |-> |P x| -> |P y|). *)
Definition Eq (x y : Combination) : Ty :=
  TAll (fun P => Arrow (TFrz (Fk P x)) (TFrz (Fk P y))).
Theorem refl_derived : forall x, V ('K1 'I) (Eq x x).
Proof.
  intros x. apply V_all; intros P w Hw. pose proof (eval_deterministic _ _ Hw _ (eval_k _ _)) as ->.
  apply V_pi; intros p [t [Ht Hp]] w' Hw'. pose proof (eval_deterministic _ _ Hw' _ (I_eval p)) as ->.
  eapply V_lock; [exact Ht|apply V_base, Hp].
Qed.

(** With partial correctness, a proof that never returns would have every
    type; so consistency is about proofs that return. *)
Theorem no_proof_tt_ff : forall r w w', has r (Eq (Sm tt) (Sm ff)) ->
  r @ m1.P_ttff ==> w -> w @ tt ==> w' -> False.
Proof.
  intros r w w' H Hw Hw'.
  pose proof (H _ w Hw) as Hw2.
  assert (Htt : has tt (TFrz (Fk (Sm m1.P_ttff) (Sm tt)))).
  { exists Bool; split; [eapply eval_pair; [apply eval_val|apply eval_val|exact m1.P_tt]|exact m1.tt_Bool]. }
  destruct (Hw2 tt Htt w' Hw') as [t [Ht Hw'']].
  destruct (eval_pair_inv _ _ _ Ht) as [x [y [Hx [Hy Hxy]]]]. inversion Hx; inversion Hy; subst.
  pose proof (eval_deterministic _ _ Hxy _ m1.P_ff) as ->.
  exact (no_value_Empty _ Hw'').
Qed.

(** pick: Pi Bool (c |-> |c (A*B)|), for types A, B of the companion;
    the boolean stays in the type as data. *)
Lemma frz_app_left_respects : forall h, respects (fun e => TFrz (Fk e h)).
Proof.
  intros h e v He w; cbn [has]; split; intros [t [Ht Hw]]; exists t; split; try exact Hw.
  - destruct (eval_pair_inv _ _ _ Ht) as [x [y [Hx [Hy Hxy]]]].
    pose proof (eval_deterministic _ _ Hx _ He) as ->. eapply eval_pair; [apply eval_val|exact Hy|exact Hxy].
  - destruct (eval_pair_inv _ _ _ Ht) as [x [y [Hx [Hy Hxy]]]]. inversion Hx; subst.
    eapply eval_pair; [exact He|exact Hy|exact Hxy].
Qed.

Definition pickF (A B : Combination) : Combination -> Ty := fun c => TFrz (Fk c (Sm (A '* B))).
Lemma tt_pair : forall A B, tt @ (A '* B) ==> A. Proof. intros; unfold tt; fwd. Qed.
Lemma ff_pair : forall A B, ff @ (A '* B) ==> B. Proof. intros; unfold ff; fwd. Qed.

Theorem pick_derived : forall a b A B, infer PO @ a ==> Sm A -> infer PO @ b ==> Sm B ->
  V (m2.pickab a b) (TPi (base Bool) (pickF A B)).
Proof.
  intros a b A B Ha Hb. apply V_pi; intros c Hc w Hw. apply has_base in Hc. destruct (m1.bool_values _ Hc) as [-> | ->].
  - pose proof (eval_deterministic _ _ Hw _ (m2.pick_tt a b)) as ->.
    eapply V_lock; [eapply eval_pair; [apply eval_val|apply eval_val|apply tt_pair]|apply V_base, Ha].
  - pose proof (eval_deterministic _ _ Hw _ (m2.pick_ff a b)) as ->.
    eapply V_lock; [eapply eval_pair; [apply eval_val|apply eval_val|apply ff_pair]|apply V_base, Hb].
Qed.

(** An application typed without evaluating the argument: pick (neg tt)
    gets |(neg tt) (A*B)|, the expression neg tt kept in the type. *)
Definition negtt : Combination := Fk (Sm neg) (Sm tt).
Lemma neg_typed : E negtt (base Bool).
Proof.
  eapply E_app_base; [apply E_val, V_base|apply E_val, V_base, m1.tt_Bool|].
  - apply (runp_sound 400); vm_compute; reflexivity.
  - apply (runp_sound 800); vm_compute; reflexivity.
Qed.
Theorem pick_negtt_derived : forall a b A B, infer PO @ a ==> Sm A -> infer PO @ b ==> Sm B ->
  E (Fk (Sm (m2.pickab a b)) negtt) (TFrz (Fk negtt (Sm (A '* B)))).
Proof.
  intros a b A B Ha Hb.
  change (TFrz (Fk negtt (Sm (A '* B)))) with (pickF A B negtt).
  eapply E_app; [apply E_val, pick_derived; assumption|apply neg_typed|apply frz_app_left_respects].
Qed.

(** rep': Pi Nat (n |-> |arrty n|), where arrty computes Array[Nat, n]. *)
Definition idxp_body : Combination := Eval vm_compute in to_tree
  (star "self" (star "n" (Ref "n" @@ (Val Lf ''* star "m" (Val Lf @@ (Ref "self" @@ Ref "m")))))).
Definition idxp : Combination := Z idxp_body.
Lemma idxp_eval : forall k, idxp @ numeral k ==> idx k.
Proof.
  induction k as [|k IH]; apply Z_unfold; unfold idxp_body; cbn [numeral idx]; unfold zero, succ.
  - fwd.
  - change (idxp @ numeral k ==> idx k) in IH. Local Opaque idxp. fwd.
Qed.
Definition arrty : Combination := Eval cbn -[idxp code Nat array_nm] in to_tree
  (star "n" (Val (Sm (Sm (Sm Lf))) @@ (Val (Sm Lf) @@ (Val (Sm array_nm) @@ (Val (Sm (code Nat)) @@ (op idxp @@ Ref "n")))))).
Lemma arrty_eval : forall k, arrty @ numeral k ==> Array Nat (idx k).
Proof. intros k. pose proof (idxp_eval k). unfold arrty, Array, array_tag. fwd. Qed.

Theorem rep_derived : V m2.repp (TPi (base Nat) (fun n => TFrz (Fk (Sm arrty) n))).
Proof.
  apply V_pi; intros a Ha w Hw. apply has_base in Ha. destruct (m2.nat_values _ Ha) as [k ->].
  pose proof (eval_deterministic _ _ Hw _ (m2.repp_eval k)) as ->.
  eapply V_lock; [eapply eval_pair; [apply eval_val|apply eval_val|apply arrty_eval]|apply V_base, m2.arr_typed].
Qed.
(** Unlocking the type of pick (neg tt): it has the type |B|. *)
Lemma negtt_pair : forall A B, Fk negtt (Sm (A '* B)) ==> B.
Proof.
  intros A B. assert (Hn : negtt ==> ff) by (apply (runp_sound 200); vm_compute; reflexivity).
  eapply eval_pair; [exact Hn|apply eval_val|apply ff_pair].
Qed.
Theorem pick_negtt_unlocked : forall a b A B, infer PO @ a ==> Sm A -> infer PO @ b ==> Sm B ->
  E (Fk (Sm (m2.pickab a b)) negtt) (base B).
Proof. intros a b A B Ha Hb. apply (E_unlock _ (Fk negtt (Sm (A '* B)))); [exact (pick_negtt_derived a b A B Ha Hb)|apply negtt_pair]. Qed.
Print Assumptions rep_derived.
Print Assumptions pick_negtt_unlocked.
Print Assumptions pick_negtt_derived.
