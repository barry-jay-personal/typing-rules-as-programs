(** * Futamura probe 11, part G: power through the constructors of Optimise.

    Uncurried: the naive tree [blocked = S2[K1 power, pairv 3]] is
    untagged, so [opt_branch_statrec R @ blocked] is [branch_statrec R @ blocked].  With
    static and eta only, or with pair added, nothing changes; with all
    four rules the result is the residual [lambda x. mult (mult x x) x].
    Curried: the value [cp3] of [cpower @ 3] needs the pair rule. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing functions fut_mix fut_mix_sound3 fut5_mix fut5_curry fut5_power
  fut6_mix fut6_sound2 fut6_pe fut6_power.
From BigStep Require Import fut11_walk fut11_sound3 fut11_rules fut11_carrier fut11_ontology fut11_opt.
Set Default Proof Using "Type".

Lemma MIX2_WALK : forall v w, MIX2 v w -> WALK R_mix2 v w.
Proof.
  apply (MIX2_ind2 (fun v w _ => WALK R_mix2 v w) (fun g f w _ => SIMPW R_mix2 g f w));
    try (intros; econstructor; try reflexivity; eassumption).
  - intros b; apply SW_k1res; right; reflexivity.
  - intros a f Hk Hi Hp; apply SW_other; [exact Hk|intros E; destruct (Hi E)| |reflexivity].
    intros c s Ea Ef; destruct (Hp c s Ea Ef).
Qed.

Lemma blocked_untagged : tag_of blocked = None. Proof. reflexivity. Qed.
Lemma cp3_untagged : tag_of cp3 = None. Proof. reflexivity. Qed.

(** ** Uncurried power *)

Theorem opt_branch_statrec_mix_blocked : opt_branch_statrec R_mix @ blocked ==> blocked.
Proof. apply opt_by_untagged; [reflexivity|apply branch_statrec_mix, mix_blocked]. Qed.

Theorem opt_branch_statrec_mix2_blocked : opt_branch_statrec R_mix2 @ blocked ==> blocked.
Proof. apply opt_by_untagged; [reflexivity|apply branch_statrec_complete, MIX2_WALK, MIX2_blocked]. Qed.

Theorem opt_branch_statrec_mix3_blocked : opt_branch_statrec R_mix3 @ blocked ==> residual.
Proof.
  apply opt_by_untagged; [reflexivity|apply branch_statrec_mix3].
  apply (proj1 (partial_eval_iff power (unum 3) residual)), partial_eval_power_3.
Qed.

(** ** Curried power *)

Theorem opt_branch_statrec_mix2_cp3 : opt_branch_statrec R_mix2 @ cp3 ==> residual.
Proof. apply opt_by_untagged; [reflexivity|apply branch_statrec_complete, MIX2_WALK, MIX2_cp3]. Qed.

Theorem opt_branch_statrec_mix3_cp3 : opt_branch_statrec R_mix3 @ cp3 ==> residual.
Proof. apply opt_by_untagged; [reflexivity|apply branch_statrec_mix3, mix3_cp3]. Qed.

Ltac by_run11 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Lemma mix_cp3 : mix @ cp3 ==> cp3. Proof. by_run11. Qed.

Theorem opt_branch_statrec_mix_cp3 : opt_branch_statrec R_mix @ cp3 ==> cp3.
Proof. apply opt_by_untagged; [reflexivity|apply branch_statrec_mix, mix_cp3]. Qed.
