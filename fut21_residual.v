(** * Futamura probe 21, part A: does simp_all (R_mix3) give the same residual on power?
    Barry (2026-11-25): "yes, check the residual and run probe 21". *)
From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing functions fut5_power fut6_power fut11_walk fut12_power.
From BigStep Require Import fut16_lwalk fut16_carrier fut16_opt.
Set Default Proof Using "Type".
Ltac by_run21 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Theorem branch_statrec_all_sp3 : branch_statrec R_mix3 @ sp3 ==> residual. Proof. by_run21. Qed.
Theorem opt_statrec_all_sp3 : opt_statrec R_mix3 @ sp3 ==> residual. Proof. by_run21. Qed.
Theorem optim_statrec_all_sp3 : optim_statrec R_mix3 @ sp3 ==> residual.
Proof. apply tagged_eval, carrierL_untagged; [reflexivity|apply opt_statrec_all_sp3]. Qed.
