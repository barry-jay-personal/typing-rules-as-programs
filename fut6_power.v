(** * Futamura probe 6, part D: utility of partial_eval on power.

    [power] is the uncurried power of fut5_power.v (Church pairs, real
    unary [mult]).  [partial_eval @ power @r 3] produces exactly the
    compiled [\x. mult (mult x x) x] of fut5_power.v, with no [curry]:
    the unfolding rule turns [S2[K1 power, pairv 3]] into
    [S2[K1 (S2[I,K1 h]), pairv 3]], the pair rule into [mix3 (h @ 3)],
    and so on down to [h @ 1 = I]; eta removes [S2[K1 mult, I]]. *)

From Stdlib Require Import String List NArith.
From BigStep Require Import tree typing functions fut_mix fut5_mix fut5_power.
From BigStep Require Import fut6_mix fut6_sound2 fut6_pe.
Set Default Proof Using "Type".

Ltac by_runX := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Theorem partial_eval_power_3 : partial_eval @ power @r unum 3 ==> residual. Proof. by_runX. Qed.

Theorem residual_2' : residual @ unum 2 ==> unum 8. Proof. exact residual_2. Qed.

(** By [partial_eval_correct], the residual also agrees with [power] at
    every second component. *)
Corollary residual_power : forall d v, power @ (unum 3 '* d) ==> v -> residual @ d ==> v.
Proof. intros d v H; exact (partial_eval_correct _ _ _ _ _ H partial_eval_power_3). Qed.

Corollary power_residual : forall d v, residual @ d ==> v -> power @ (unum 3 '* d) ==> v.
Proof. intros d v H; exact (partial_eval_complete _ _ _ _ _ partial_eval_power_3 H). Qed.

(** [mix3] agrees with [mix2] on the curried route (cp3 of fut5_power.v). *)
Theorem mix3_cp3 : mix3 @ cp3 ==> residual. Proof. by_runX. Qed.
