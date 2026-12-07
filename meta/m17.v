(** * Meta-theory: checking whether Conv is needed (2026-12-01). *)
From Stdlib Require Import String List Bool Arith Lia.
From BigStep Require Import tree typing soundness paper_ontology booleans functions identifiers.
From Meta Require Import m13 m14 m15 m16.
Local Notation PO := paper_ontology.

(** The value rules are complete for the meaning. *)
Theorem Vc_complete : forall T v, has v T -> Vc v T.
Proof.
  induction T as [A IHA F IHF|F IHF|e]; intros v H.
  - apply Vc_pi; intros a Ha w Hw. apply IHF, (H a Ha w Hw).
  - apply Vc_all; intros a w Hw. apply IHF, (H a w Hw).
  - destruct H as [t [Ht Hv]]. exact (Vc_frozen _ _ _ Ht Hv).
Qed.
Corollary Vc_iff_has : forall v T, Vc v T <-> has v T.
Proof. intros v T; split; [intros H; apply V_sound, Vc_V, H|apply Vc_complete]. Qed.

(** So Conv is admissible for quoted values: any type with the same values will do. *)
Lemma conv_val : forall v T T', Ed (Sm v) T -> (forall w, has w T -> has w T') -> Ed (Sm v) T'.
Proof.
  intros v T T' H HT. apply Ed_val, Vc_complete, HT.
  apply (Ed_sound _ _ H v (eval_val v)).
Qed.
Print Assumptions conv_val.

(** pick (neg tt) : |B| without Conv: the conversion is folded into the
    family, which gives |B| at the frozen neg tt and |c (A*B)| elsewhere. *)
From Meta Require m1 m2.
Definition pickF' (A B : Combination) : Combination -> Ty :=
  fun c => if combination_eq_dec c negtt then base B else TFrz (Fk c (Sm (A '* B))).

Lemma pickF'_respects : forall A B, respects (pickF' A B).
Proof.
  intros A B e v He w. unfold pickF'.
  destruct (combination_eq_dec e negtt) as [->|N1]; destruct (combination_eq_dec (Sm v) negtt) as [E1|N2];
    try discriminate.
  - assert (Hv : v = ff) by (apply (eval_deterministic _ _ He), (runp_sound 200); vm_compute; reflexivity). subst v.
    rewrite has_base. cbn [has]. split.
    + intros Hw. exists B; split; [eapply eval_pair; [apply eval_val|apply eval_val|apply ff_pair]|exact Hw].
    + intros [t [Ht Hw]]. destruct (eval_pair_inv _ _ _ Ht) as [x [y [Hx [Hy Hxy]]]]. inversion Hx; inversion Hy; subst.
      pose proof (eval_deterministic _ _ Hxy _ (ff_pair A B)) as ->. exact Hw.
  - exact (frz_app_left_respects (Sm (A '* B)) e v He w).
Qed.

Definition Tneg : Combination := Eval vm_compute in
  match runp 400 (infer PO @ neg) with Some (Sm T) => T | _ => Lf end.
Lemma neg_typed_d : Ed negtt (base Bool).
Proof.
  apply (Ed_app _ _ (base Tneg)).
  - apply Ed_val, Vc_complete, (proj2 (has_base _ _)). apply (runp_sound 400); vm_compute; reflexivity.
  - apply (TApp_base _ Bool); [apply Ed_val, Vc_complete, (proj2 (has_base _ _)), m1.tt_Bool|].
    apply (runp_sound 800); vm_compute; reflexivity.
Qed.

Theorem pick_negtt_noconv : forall a b A B, infer PO @ a ==> Sm A -> infer PO @ b ==> Sm B ->
  Ed (Fk (Sm (m2.pickab a b)) negtt) (base B).
Proof.
  intros a b A B Ha Hb.
  assert (E0 : pickF' A B negtt = base B) by (unfold pickF'; destruct (combination_eq_dec negtt negtt); [reflexivity|contradiction]).
  rewrite <- E0. eapply Ed_app; [|apply TApp_pi; [exact neg_typed_d|apply pickF'_respects]].
  apply Ed_val, Vc_complete. intros c Hc w Hw. apply has_base in Hc. destruct (m1.bool_values _ Hc) as [-> | ->].
  - pose proof (eval_deterministic _ _ Hw _ (m2.pick_tt a b)) as ->. unfold pickF'.
    destruct (combination_eq_dec (Sm tt) negtt) as [E1|_]; [discriminate|].
    exists A; split; [eapply eval_pair; [apply eval_val|apply eval_val|apply tt_pair]|exact Ha].
  - pose proof (eval_deterministic _ _ Hw _ (m2.pick_ff a b)) as ->. unfold pickF'.
    destruct (combination_eq_dec (Sm ff) negtt) as [E1|_]; [discriminate|].
    exists B; split; [eapply eval_pair; [apply eval_val|apply eval_val|apply ff_pair]|exact Hb].
Qed.
Print Assumptions pick_negtt_noconv.
