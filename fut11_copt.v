(** * Futamura probe 11, part J5: the typed constructors of Optimise.

    [opt_cwalk R = opt_by (cwalk OP R)], one for each set [R] of MIX
    rules, is a member of [Optimise] and a typed optimiser outright.
    On power, the checked bwalk with all four rules gives the residual,
    as the unchecked one does. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness functions updates fut_mix fut5_mix fut5_curry fut5_power
  fut6_mix fut6_power fut7_opt fut9_typed.
From BigStep Require Import fut11_walk fut11_carrier fut11_ontology fut11_opt fut11_typed fut11_cwalk fut11_csound2.
Set Default Proof Using "Type".

Local Notation OP := optimise_ontology.
Ltac by_run11 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Theorem cwalk_concrete : forall R, concreteb (cwalk OP R) = true.
Proof. intros [[|] [|] [|] [|]]; vm_compute; reflexivity. Qed.

Definition opt_cwalk (R : rules) : Combination := opt_by (cwalk OP R).

Theorem opt_cwalk_typed : forall R, infer OP @ opt_cwalk R ==> Sm Optimise.
Proof. intros R; apply opt_by_typed, cwalk_concrete. Qed.

Theorem opt_cwalk_typed_optimiser : forall R, typed_optimiser OP (opt_cwalk R).
Proof.
  intros R; apply opt_by_typed_optimiser; [apply cwalk_optimiser|].
  intros p q _ H; exact (proj2 (cwalk_typed_optimiser OP R optimise_ontology_sound) p q H).
Qed.

(** ** Power *)

Theorem cwalk_blocked : cwalk OP R_mix3 @ blocked ==> residual.
Proof. by_run11. Qed.

Theorem cwalk_cp3 : cwalk OP R_mix2 @ cp3 ==> residual.
Proof. by_run11. Qed.

Theorem opt_cwalk_blocked : opt_cwalk R_mix3 @ blocked ==> residual.
Proof. apply opt_by_untagged; [reflexivity|apply cwalk_blocked]. Qed.

Theorem opt_cwalk_cp3 : opt_cwalk R_mix2 @ cp3 ==> residual.
Proof. apply opt_by_untagged; [reflexivity|apply cwalk_cp3]. Qed.
