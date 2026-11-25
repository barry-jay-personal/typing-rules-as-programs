(** * Probe 28: the projections with the one member opt = optL R_mix3 (all four rules).
    Barry (2026-11-25): "yes, draft it with (b)" -- the type Optimise with one member. *)
From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions fut_mix fut7_opt fut9_typed
  fut2_interp fut3_types fut11_walk fut15_spec fut15_proj1 fut15_proj23.
From BigStep Require Import fut16_lwalk fut16_carrier fut16_ontology fut16_opt fut16_futamura.
Set Default Proof Using "Type".
Local Notation OL := OLont.
Ltac by_run28 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Definition oA : Combination := optim_statrec R_mix3.
Definition targetA : Combination := Eval vm_compute in
  (match runp 40 (typed_spec @ oA @r MB @r interp2 @r src2) with Some t => t | None => Lf end).
Definition compilerA : Combination := Eval vm_compute in (match runp 40 (compiler_e oA) with Some t => t | None => Lf end).
Definition cogenA : Combination := Eval vm_compute in (match runp 40 (cogen_e oA) with Some t => t | None => Lf end).

Theorem first_projection_eval_A : typed_spec @ oA @r MB @r interp2 @r src2 ==> targetA. Proof. by_run28. Qed.
Theorem second_projection_eval_A : compiler_e oA ==> compilerA. Proof. by_run28. Qed.
Theorem third_projection_eval_A : cogen_e oA ==> cogenA. Proof. by_run28. Qed.
Theorem compilerA_src2 : compilerA @ src2 ==> targetA. Proof. by_run28. Qed.
Theorem cogenA_interp2 : cogenA @ interp2 ==> compilerA. Proof. by_run28. Qed.

Theorem projections_A_typed :
  infer OL @ targetA ==> Sm (Fun Bool Bool) /\
  infer OL @ compilerA ==> Sm (Fun Src (Fun Bool Bool)) /\
  infer OL @ cogenA ==> Sm (Fun IT (Fun Src (Fun Bool Bool))).
Proof.
  pose proof (proj2 (evaluation_preserves_typing OL OLont_sound)) as S.
  split; [|split].
  - exact (S _ _ _ first_projection_eval_A (first_projection_typed_L oA (optim_statrec_typed R_mix3))).
  - exact (S _ _ _ second_projection_eval_A (second_projection_typed_L oA (optim_statrec_typed R_mix3))).
  - exact (S _ _ _ third_projection_eval_A (third_projection_typed_L oA (optim_statrec_typed R_mix3))).
Qed.

Theorem targetA_correct : forall d v, targetA @ d ==> v <-> interp2 @ src2 @r d ==> v.
Proof. intros d v; exact (typed_spec_correct oA Bool Bool _ _ _ d v (optim_statrec_optimiser R_mix3) first_projection_eval_A). Qed.

Theorem projections_A_sizes : tree_size targetA = 438 /\ tree_size compilerA = 10236 /\ tree_size cogenA = 19879.
Proof. vm_compute; split; [reflexivity|split; reflexivity]. Qed.
