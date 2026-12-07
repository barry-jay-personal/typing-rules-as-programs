(** * r142 (2026-12-07): a function type between two empty proof types is inhabited.
    In the combined ontology of r141, at sort B: F = 'K1 ff (false everywhere), I (b itself).
    Neither F = T nor I = T has a proof, but imp F I = T does (by boolean case),
    so modus ponens gives a lambda program of type Pf[F = T] -> Pf[I = T].
    No ex falso is needed: the pointwise implication carries it. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions booleans department logic_typing.
From Reflect Require Import r97 r98 r99 r101 r102 r103 r104 r108 r109 r119 r120 r121 r123 r141.
Open Scope string_scope.

Local Notation CO := combined_ontology.
Definition FB : Combination := 'K1 ff.

Lemma no_proof_F : forall v, ~ infer CO @ v ==> Sm (Pf (ThmJ sB FB)).
Proof.
  intros v H. destruct (combined_Pf_logically_sound v _ H) as [Hh _].
  unfold ThmJ, EqJ in Hh; cbn [holdsJ] in Hh.
  assert (E1 : FB @ tt ==> ff) by (unfold FB; evaluate).
  apply (Hh tt vals_tt ff) in E1.
  assert (E2 : T @ tt ==> tt) by (unfold T; evaluate).
  pose proof (eval_deterministic _ _ E1 _ E2) as E. discriminate E.
Qed.

Lemma no_proof_I : forall v, ~ infer CO @ v ==> Sm (Pf (ThmJ sB 'I)).
Proof.
  intros v H. destruct (combined_Pf_logically_sound v _ H) as [Hh _].
  unfold ThmJ, EqJ in Hh; cbn [holdsJ] in Hh.
  assert (E1 : 'I @ ff ==> ff) by evaluate.
  apply (Hh ff vals_ff ff) in E1.
  assert (E2 : T @ ff ==> tt) by (unfold T; evaluate).
  pose proof (eval_deterministic _ _ E1 _ E2) as E. discriminate E.
Qed.

Definition c_imp : Combination := crt (by_case_B (impP FB 'I)).
Lemma c_imp_check : chkS4 c_imp = ThmJ sB (impP FB 'I).
Proof. vm_compute. reflexivity. Qed.
Definition p_imp : Combination := 'tagged[sg c_imp, Fk pf_nm (ThmJ sB (impP FB 'I))].

Theorem empty_to_empty_inhabited :
  infer CO @ mp_with sB FB 'I p_imp ==> Sm (Fun (Pf (ThmJ sB FB)) (Pf (ThmJ sB 'I))) /\
  (forall v, ~ infer CO @ v ==> Sm (Pf (ThmJ sB FB))) /\ (forall v, ~ infer CO @ v ==> Sm (Pf (ThmJ sB 'I))).
Proof.
  destruct CO_Pf_Sg as [HP HS]. split; [|split; [exact no_proof_F|exact no_proof_I]].
  apply mp_with_typed; [reflexivity|]. apply (Pf_intro_O CO HP HS); [exact c_imp_check|reflexivity].
Qed.

Print Assumptions empty_to_empty_inhabited.
