(** * Futamura probe 16, part F: the projections with a light member.

    The typings of fut15 hold in the light ontology for every
    [o : OptimiseL].  With [oL = optim_statrec R_mix] the compiler and the
    compiler generator are now computed: the target has 438 nodes, the
    compiler 4862 and the compiler generator 9131. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions fut_mix fut7_opt fut9_typed
  fut2_interp fut3_types fut11_walk fut15_spec fut15_proj1 fut15_proj23.
From BigStep Require Import fut16_lwalk fut16_carrier fut16_ontology fut16_opt.
Set Default Proof Using "Type".

Local Notation OL := OLont.
Ltac by_run16 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Lemma infer_spec_L : infer OL @ typed_spec ==> Sm typed_spec. Proof. apply concrete_is_self_typed, typed_spec_concrete. Qed.
Lemma infer_src2_L : infer OL @ src2 ==> Sm Src. Proof. by_run16. Qed.

Section Typed.
Variable o : Combination.
Hypothesis Ho : infer OL @ o ==> Sm OptimiseL.

Ltac typed_spec_o := eapply ie_fork; [eapply ie_fork; [apply ie_stem, infer_spec_L|apply ie_stem, Ho|by_run16]|apply ie_stem; by_run16|by_run16].

Theorem first_projection_typed_L : infer_expression OL @ (typed_spec @ o @r MB @r interp2 @r src2) ==> Sm (Fun Bool Bool).
Proof using Ho.
  eapply ie_fork; [eapply ie_fork; [typed_spec_o|apply ie_stem; by_run16|by_run16]|apply ie_stem, infer_src2_L|by_run16].
Qed.

Theorem second_projection_typed_L : infer_expression OL @ compiler_e o ==> Sm (Fun Src (Fun Bool Bool)).
Proof using Ho.
  unfold compiler_e. eapply ie_fork; [eapply ie_fork; [typed_spec_o|typed_spec_o|by_run16]|apply ie_stem; by_run16|by_run16].
Qed.

Theorem third_projection_typed_L : infer_expression OL @ cogen_e o ==> Sm (Fun IT (Fun Src (Fun Bool Bool))).
Proof using Ho.
  unfold cogen_e. eapply ie_fork; [eapply ie_fork; [typed_spec_o|typed_spec_o|by_run16]|typed_spec_o|by_run16].
Qed.
End Typed.

(** ** Computed, with [oL = optim_statrec R_mix] *)

Definition oL : Combination := optim_statrec R_mix.

Definition targetL : Combination := Eval vm_compute in
  (match runp 40 (typed_spec @ oL @r MB @r interp2 @r src2) with Some t => t | None => Lf end).
Definition compilerL : Combination := Eval vm_compute in (match runp 40 (compiler_e oL) with Some t => t | None => Lf end).
Definition cogenL : Combination := Eval vm_compute in (match runp 40 (cogen_e oL) with Some t => t | None => Lf end).

Theorem first_projection_eval_L : typed_spec @ oL @r MB @r interp2 @r src2 ==> targetL. Proof. by_run16. Qed.
Theorem second_projection_eval_L : compiler_e oL ==> compilerL. Proof. by_run16. Qed.
Theorem third_projection_eval_L : cogen_e oL ==> cogenL. Proof. by_run16. Qed.
Theorem compilerL_src2 : compilerL @ src2 ==> targetL. Proof. by_run16. Qed.
Theorem cogenL_interp2 : cogenL @ interp2 ==> compilerL. Proof. by_run16. Qed.

Theorem projections_L_typed :
  infer OL @ targetL ==> Sm (Fun Bool Bool) /\
  infer OL @ compilerL ==> Sm (Fun Src (Fun Bool Bool)) /\
  infer OL @ cogenL ==> Sm (Fun IT (Fun Src (Fun Bool Bool))).
Proof.
  pose proof (proj2 (evaluation_preserves_typing OL OLont_sound)) as S.
  split; [|split].
  - exact (S _ _ _ first_projection_eval_L (first_projection_typed_L oL (optim_statrec_typed R_mix))).
  - exact (S _ _ _ second_projection_eval_L (second_projection_typed_L oL (optim_statrec_typed R_mix))).
  - exact (S _ _ _ third_projection_eval_L (third_projection_typed_L oL (optim_statrec_typed R_mix))).
Qed.

Theorem targetL_correct : forall d v, targetL @ d ==> v <-> interp2 @ src2 @r d ==> v.
Proof. intros d v; exact (typed_spec_correct oL Bool Bool _ _ _ d v (optim_statrec_optimiser R_mix) first_projection_eval_L). Qed.

Theorem projections_L_sizes : tree_size targetL = 438 /\ tree_size compilerL = 4862 /\ tree_size cogenL = 9131.
Proof. vm_compute; split; [reflexivity|split; reflexivity]. Qed.
