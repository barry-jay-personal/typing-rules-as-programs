(** * Futamura probe 15, part B: the first projection, typed exactly.

    Interpreter [interp2] of boolean formulas, source [src2] (paper_fut2's
    running example), optimiser [o = opt_cwalk R_mix] of type Optimise,
    constructor [MB = mk_fun Bool Bool].  The expression
    [typed_spec @ o @r MB @r interp2 @r src2] has expression type [Bool --> Bool];
    its value, the target, has that type, and computes as [interp2 @ src2]. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions fut_mix fut7_opt fut9_typed
  fut2_interp fut3_types fut11_walk fut11_ontology fut11_opt fut11_cwalk fut11_csound2 fut11_copt.
From BigStep Require Import fut15_spec.
Set Default Proof Using "Type".

Local Notation OP := optimise_ontology.
Ltac by_run15 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Definition o : Combination := opt_cwalk R_mix.
Definition MB : Combination := mk_fun Bool Bool.
Definition Src : Combination := E src2.

Lemma infer_o : infer OP @ o ==> Sm Optimise. Proof. exact (opt_cwalk_typed R_mix). Qed.
Lemma infer_typed_spec : infer OP @ typed_spec ==> Sm typed_spec. Proof. apply concrete_is_self_typed, typed_spec_concrete. Qed.
Lemma infer_src2 : infer OP @ src2 ==> Sm Src. Proof. by_run15. Qed.

Local Opaque o.

Theorem first_projection_typed :
  infer_expression OP @ (typed_spec @ o @r MB @r interp2 @r src2) ==> Sm (Fun Bool Bool).
Proof.
  eapply ie_fork; [eapply ie_fork; [eapply ie_fork; [eapply ie_fork; [apply ie_stem, infer_typed_spec|apply ie_stem, infer_o|by_run15]
    |apply ie_stem; by_run15|by_run15]|apply ie_stem; by_run15|by_run15]|apply ie_stem, infer_src2|by_run15].
Qed.

Local Transparent o.

Definition target : Combination := Eval vm_compute in
  (match runp 40 (typed_spec @ o @r MB @r interp2 @r src2) with Some t => t | None => Lf end).

Theorem first_projection_eval : typed_spec @ o @r MB @r interp2 @r src2 ==> target.
Proof. by_run15. Qed.

Theorem first_projection : infer OP @ target ==> Sm (Fun Bool Bool).
Proof.
  exact (proj2 (evaluation_preserves_typing OP optimise_ontology_sound) _ _ _ first_projection_eval first_projection_typed).
Qed.

Theorem target_correct : forall d v, target @ d ==> v <-> interp2 @ src2 @r d ==> v.
Proof. intros d v; exact (typed_spec_correct o Bool Bool _ _ _ d v (opt_by_optimiser _ (cwalk_optimiser _ _)) first_projection_eval). Qed.
