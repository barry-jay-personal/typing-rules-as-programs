(** * Futamura probe 11, part C: mix, mix2 and mix3 are walks.

    [branch_statrec R_mix3] computes exactly as [mix3], and [branch_statrec R_mix] exactly as
    [mix], for every argument.  [branch_statrec R_mix2] computes as [mix2] wherever
    it terminates ([mix2] has no soundness theorem, so the converse is
    left open). *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing functions fut_mix fut_mix_sound3 fut5_mix fut6_mix fut6_sound2.
From BigStep Require Import fut11_walk fut11_sound3.
Set Default Proof Using "Type".

Lemma Z_not_uncurry' : forall b c, Z b = 'S2['I,'K1 c] -> False.
Proof. intros b c E; exact (Z_not_uncurry b c E). Qed.

(** ** mix3 *)

Lemma WALK_MIX3 : forall v w, WALK R_mix3 v w -> MIX3 v w.
Proof.
  apply (WALK_ind2 R_mix3 (fun v w _ => MIX3 v w) (fun g f w _ => SIMP3 g f w));
    try (intros; econstructor; eassumption).
  - intros a b [E| ->]; [discriminate|apply S3_fix].
  - intros a f Hk Hi Hp Hz; apply S3_other; [exact Hk| | |].
    + intros E; specialize (Hi E); discriminate.
    + intros c s Ea Ef; specialize (Hp c s Ea Ef); discriminate.
    + intros b s Ea Ef; specialize (Hz b s Ea Ef); discriminate.
Qed.

Lemma MIX3_WALK : forall v w, MIX3 v w -> WALK R_mix3 v w.
Proof.
  apply (MIX3_ind2 (fun v w _ => WALK R_mix3 v w) (fun g f w _ => SIMPW R_mix3 g f w));
    try (intros; econstructor; try reflexivity; eassumption).
  - intros b; apply SW_k1res; right; reflexivity.
  - intros a f Hk Hi Hp Hz; apply SW_other; [exact Hk| | |].
    + intros E; destruct (Hi E).
    + intros c s Ea Ef; destruct (Hp c s Ea Ef).
    + intros b s Ea Ef; destruct (Hz b s Ea Ef).
Qed.

Theorem branch_statrec_mix3 : forall v w, branch_statrec R_mix3 @ v ==> w <-> mix3 @ v ==> w.
Proof.
  intros v w; rewrite branch_statrec_iff_spec, mix3_iff_spec; split; [apply WALK_MIX3|apply MIX3_WALK].
Qed.

(** ** mix *)

Lemma WALK_MIX : forall v w, WALK R_mix v w -> MIX v w.
Proof.
  apply (WALK_ind2 R_mix (fun v w _ => MIX v w) (fun g f w _ => SIMP g f w));
    try (intros; econstructor; eassumption); try discriminate.
  - intros a b [E| ->]; [discriminate|apply S_fix].
  - intros a f Hk Hi _ _; apply S_other; [exact Hk|intros E; specialize (Hi E); discriminate].
Qed.

Lemma MIX_WALK : forall v w, MIX v w -> WALK R_mix v w.
Proof.
  apply (MIX_ind2 (fun v w _ => WALK R_mix v w) (fun g f w _ => SIMPW R_mix g f w));
    try (intros; econstructor; try reflexivity; eassumption).
  - intros b; apply SW_k1res; right; reflexivity.
  - intros a f Hk Hi; apply SW_other; [exact Hk|intros E; destruct (Hi E)|reflexivity|reflexivity].
Qed.

Theorem branch_statrec_mix : forall v w, branch_statrec R_mix @ v ==> w <-> mix @ v ==> w.
Proof.
  intros v w; rewrite branch_statrec_iff_spec, mix_iff_spec; split; [apply WALK_MIX|apply MIX_WALK].
Qed.

(** ** mix2 *)

Lemma WALK_MIX2 : forall v w, WALK R_mix2 v w -> MIX2 v w.
Proof.
  apply (WALK_ind2 R_mix2 (fun v w _ => MIX2 v w) (fun g f w _ => SIMP2 g f w));
    try (intros; econstructor; eassumption); try discriminate.
  - intros a b [E| ->]; [discriminate|apply S2_fix].
  - intros a f Hk Hi Hp _; apply S2_other; [exact Hk| |].
    + intros E; specialize (Hi E); discriminate.
    + intros c s Ea Ef; specialize (Hp c s Ea Ef); discriminate.
Qed.

Theorem branch_statrec_mix2 : forall v w, branch_statrec R_mix2 @ v ==> w -> mix2 @ v ==> w.
Proof. intros v w H; apply mix2_complete, WALK_MIX2, branch_statrec_iff_spec, H. Qed.
