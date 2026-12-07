(** * Probe 27: the bwalk (all four rules) is not a typed optimiser (Barry 2026-11-25: "yes, draft 13.4 with typed optimiser"). *)
From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness functions fut_mix fut2_check fut7_opt fut9_typed.
From BigStep Require Import fut11_walk fut11_ontology fut11_typed.
Set Default Proof Using "Type".
Local Notation OP := optimise_ontology.
Ltac by_run27 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Theorem branch_statrec_ex_branch : branch_statrec R_mix3 @ ex_branch ==> ex_branch'. Proof. by_run27. Qed.

Theorem branch_statrec_not_typed_optimiser : ~ typed_optimiser OP (branch_statrec R_mix3).
Proof.
  intros [_ H]. destruct (H _ _ branch_statrec_ex_branch _ _ _ ex_branch_typed_OP ex_branch_app_OP) as [Tq [Hq _]].
  exact (ex_branch'_untyped_OP Tq Hq).
Qed.
