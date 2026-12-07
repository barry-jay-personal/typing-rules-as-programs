(** * r144 (2026-12-07): commutativity of addition as a value of its proof type,
    and the type of transitivity, in the combined ontology of r141 (Figure 1 of the companion).
    plus_commutes = tagged[sg cert_comm, Fk pf_nm J], J = plus =_{N*N} plus o swap. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions booleans department.
From Reflect Require Import r97 r98 r99 r101 r102 r104 r109 r119 r120 r121 r123 r132 r141.
Open Scope string_scope.

Local Notation CO := combined_ontology.

Definition J_plus_comm : Combination := EqJ (Fk sN sN) plusP (comp plusP (pr 'snd 'fst)).
Definition plus_commutes : Combination := 'tagged[sg cert_comm, Fk pf_nm J_plus_comm].

Theorem comm_proof_typed : infer CO @ plus_commutes ==> Sm (Pf J_plus_comm).
Proof.
  destruct CO_Pf_Sg as [HP HS].
  apply (Pf_intro_O CO HP HS); [exact plus_comm_check|reflexivity].
Qed.

Theorem trans_type_combined : forall s f g h, validS s = true ->
  tp CO @ 'label[trF_nm] @r (Pf (EqJ s f g) '* Pf (EqJ s g h)) ==> Sm (Pf (EqJ s f h)).
Proof.
  intros s f g h V.
  exact (proj1 (proj1 (proj2 (proj2 (proof_rulesF CO combined_ontology_declares)))) s f g h V).
Qed.

Print Assumptions comm_proof_typed.
Print Assumptions trans_type_combined.
