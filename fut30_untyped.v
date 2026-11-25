(** * Probe 30 (exercise): untyped Futamura projections with the curried partial evaluator
    mix = cpe[branch_statrec] (Barry 2026-11-25: "At least as an exercise, produce a figure of untyped
    Futamura projections for comparison purposes."). *)
From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing functions fut5_mix fut7_opt fut11_walk fut21_pe fut2_interp fut15_proj1 fut15_spec.
From BigStep Require Import fut16_lwalk fut16_hsound2.
Set Default Proof Using "Type".
Ltac by_run30 := apply (runp_sound 60); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Definition mixW : Combination := cpe (opt_statrec R_mix3).
Definition targetU : Combination := Eval vm_compute in (match runp 60 (mixW @ interp2 @r src2) with Some t => t | None => Lf end).
Definition compilerU : Combination := Eval vm_compute in (match runp 60 (mixW @ mixW @r interp2) with Some t => t | None => Lf end).
Definition cogenU : Combination := Eval vm_compute in (match runp 60 (mixW @ mixW @r mixW) with Some t => t | None => Lf end).
Theorem target_U_eval : mixW @ interp2 @r src2 ==> targetU. Proof. by_run30. Qed.
Theorem compiler_U_eval : mixW @ mixW @r interp2 ==> compilerU. Proof. by_run30. Qed.
Theorem cogen_U_eval : mixW @ mixW @r mixW ==> cogenU. Proof. by_run30. Qed.
Theorem compilerU_src2 : compilerU @ src2 ==> targetU. Proof. by_run30. Qed.
Theorem cogenU_interp2 : cogenU @ interp2 ==> compilerU. Proof. by_run30. Qed.
Theorem projections_U_sizes : tree_size targetU = 399 /\ tree_size compilerU = 8909 /\ tree_size cogenU = 16208.
Proof. vm_compute; split; [reflexivity|split; reflexivity]. Qed.

Definition i2s : Combination := Eval vm_compute in (match runp 60 (interp2 @ src2) with Some t => t | None => Lf end).
Lemma interp2_src2 : interp2 @ src2 ==> i2s. Proof. by_run30. Qed.

(** The target is correct, by cpe_specialiser. *)
Theorem targetU_correct : forall d v, targetU @ d ==> v <-> interp2 @ src2 @r d ==> v.
Proof.
  intros d v. pose proof (cpe_specialiser (opt_statrec R_mix3) (opt_statrec_optimiser R_mix3) _ _ _ _ target_U_eval interp2_src2 d v) as H.
  rewrite H. split; intro K.
  - eapply eval_appl; [exact interp2_src2|exact K].
  - destruct (appl_inv _ _ _ _ K) as [x' [Hx' K']]. rewrite (eval_deterministic _ _ interp2_src2 _ Hx'); exact K'.
Qed.


(** ** The equations in general (Barry 2026-11-25: "yes, add the general lemma"),
    for mix = cpe[opt] with any optimiser opt. *)
Theorem mix_target : forall opt p s t d v, optimiser opt -> cpe opt @ p @r s ==> t ->
  (t @ d ==> v <-> p @ s @r d ==> v).
Proof.
  intros opt p s t d v Ho Ht. apply cpe_iff in Ht as [u [Hu Ht]].
  rewrite <- (Ho _ _ d v Ht). split; intro K.
  - eapply eval_appl; [exact Hu|exact K].
  - destruct (appl_inv _ _ _ _ K) as [u' [Hu' K']]. rewrite (eval_deterministic _ _ Hu _ Hu'); exact K'.
Qed.

(** Specialising mix to p gives a program that, applied to s, gives what mix gives at p and s.
    The compiler is the instance p = int; the compiler generator is the instance p = mix, s = int. *)
Theorem mix_self : forall opt p s c t, optimiser opt ->
  cpe opt @ cpe opt @r p ==> c -> cpe opt @ p @r s ==> t -> c @ s ==> t.
Proof.
  intros opt p s c t Ho Hc Ht. apply cpe_iff in Hc as [u [Hu Hc]].
  apply (Ho _ _ s t Hc). destruct (appl_inv _ _ _ _ Ht) as [u' [Hu' Ht']].
  rewrite (eval_deterministic _ _ Hu _ Hu'); exact Ht'.
Qed.

Corollary compiler_general : forall opt int s c t, optimiser opt ->
  cpe opt @ cpe opt @r int ==> c -> cpe opt @ int @r s ==> t -> c @ s ==> t.
Proof. intros; eapply mix_self; eauto. Qed.

Corollary cogen_general : forall opt int g c, optimiser opt ->
  cpe opt @ cpe opt @r cpe opt ==> g -> cpe opt @ cpe opt @r int ==> c -> g @ int ==> c.
Proof. intros; eapply mix_self; eauto. Qed.
