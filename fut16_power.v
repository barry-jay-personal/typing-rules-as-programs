(** * Futamura probe 16, part G: power through the light bwalk and its members. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing functions fut5_power fut6_power fut11_walk fut12_power.
From BigStep Require Import fut16_lwalk fut16_carrier fut16_opt.
Set Default Proof Using "Type".
Ltac by_run16 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Theorem opt_statrec_sp3 : opt_statrec R_mix @ sp3 ==> residual. Proof. by_run16. Qed.
Theorem opt_statrec_blocked : opt_statrec R_mix3 @ blocked ==> residual. Proof. by_run16. Qed.
Theorem optim_statrec_sp3 : optim_statrec R_mix @ sp3 ==> residual.
Proof. apply tagged_eval, carrierL_untagged; [reflexivity|apply opt_statrec_sp3]. Qed.
Theorem optim_statrec_blocked : optim_statrec R_mix3 @ blocked ==> residual.
Proof. apply tagged_eval, carrierL_untagged; [reflexivity|apply opt_statrec_blocked]. Qed.
