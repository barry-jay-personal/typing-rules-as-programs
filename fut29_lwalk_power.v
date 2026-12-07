(** * Probe 29: the light bwalk (all four rules) on the staged and unstaged power programs.
    Barry (2026-11-25): "Do we need to have both bwalk and walk?"; "yes, run probe 29". *)
From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing functions fut5_mix fut5_power fut11_walk fut12_power fut21_pe fut24_stage.
From BigStep Require Import fut16_lwalk fut16_hsound2.
Set Default Proof Using "Type".
Ltac by_run29 := apply (runp_sound 60); vm_compute; reflexivity.

(** Staged: the residual, curried and uncurried. *)
Theorem cpe_opt_statrec_spower : cpe (opt_statrec R_mix3) @ spower @r unum 3 ==> residual. Proof. by_run29. Qed.
Theorem cpe_opt_statrec_powerS : cpe (opt_statrec R_mix3) @ powerS @r unum 3 ==> residual. Proof. by_run29. Qed.
Theorem opt_statrec_blockedS : opt_statrec R_mix3 @ 'S2['K1 upowerS, pairv (unum 3)] ==> residual. Proof. by_run29. Qed.
Theorem pe_opt_statrec_upowerS : pe (opt_statrec R_mix3) @ upowerS @r unum 3 ==> residual.
Proof. apply pe_iff, opt_statrec_blockedS. Qed.

(** Unstaged: no residual. *)
Definition lcpP := Eval vm_compute in match runp 60 (cpe (opt_statrec R_mix3) @ powerP @r unum 3) with Some v => v | None => Lf end.
Definition lwbP := Eval vm_compute in match runp 60 (opt_statrec R_mix3 @ 'S2['K1 upowerP, pairv (unum 3)]) with Some v => v | None => Lf end.
Theorem cpe_opt_statrec_powerP : cpe (opt_statrec R_mix3) @ powerP @r unum 3 ==> lcpP. Proof. by_run29. Qed.
Theorem opt_statrec_blockedP : opt_statrec R_mix3 @ 'S2['K1 upowerP, pairv (unum 3)] ==> lwbP. Proof. by_run29. Qed.
Theorem lplain_not_residual : eqt lcpP residual = false /\ eqt lwbP residual = false /\
  tree_size lcpP = 681 /\ tree_size lwbP = 811.
Proof. vm_compute; repeat split. Qed.
