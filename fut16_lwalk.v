(** * Futamura probe 16, part A: the light bwalk.

    Barry (2026-11-24): "yes, probe option 2" (remove the ontology from
    optimisers by moving their typing out of run time).
    [opt_statrec R] is the checked bwalk with its triage test replaced by
    leaving triages as they are: it keeps tags, keeps a fork's rewrite
    only if it is not reserved, and returns every triage unchanged.  It
    runs no type inference, so it holds no ontology.  Its rewrites lie in
    the relation CW of the checked bwalk, for every ontology. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness functions updates fut_mix fut_mix_sound fut5_mix fut6_mix.
From BigStep Require Import fut6_sound1 fut6_sound2 fut7_opt fut9_typed.
From BigStep Require Import fut11_walk fut11_sound3 fut11_gsound fut11_cwalk fut11_csound fut11_ontology.
Open Scope string_scope.
Set Default Proof Using "Type".

(** [tkeep rec f0 f1 y = triage[f0,f1,y]]. *)
Definition tkeep : Combination := Eval cbv in to_tree
  (star "rec" (star "f0" (star "f1" (star "y" (''triage[Ref "f0", Ref "f1", Ref "y"]))))).

Definition statrec_body (R : rules) : Combination := cwbN (scR R) tkeep.
Definition opt_statrec (R : rules) : Combination := Z (statrec_body R).

Theorem opt_statrec_concrete : forall R, concreteb (opt_statrec R) = true.
Proof. intros [[|] [|] [|] [|]]; vm_compute; reflexivity. Qed.

