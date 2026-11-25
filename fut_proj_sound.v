(** * Futamura probe 1, part C: the projection equations, for every source.

    With [mix_preserves_applications] (part B), each projection agrees
    with what it replaces, at every argument. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates fut_mix fut_mix_sound3 fut_projections.
Set Default Proof Using "Type".

Ltac by_runQ := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** First projection, for every program and static input. *)
Theorem first_projection : forall p s v t, p @ s ==> v -> mix @ v ==> t ->
  forall d x, p @ s @r d ==> x <-> t @ d ==> x.
Proof.
  intros p s v t Hv Ht d x; rewrite <- (mix_preserves_applications v t Ht d x); split; intros H.
  - destruct (appl_inv _ _ _ _ H) as [v' [H1 H2]]. pose proof (eval_deterministic _ _ Hv _ H1) as <-; exact H2.
  - eapply eval_appl; eassumption.
Qed.

(** The compiler is [mix] after [interp]. *)
Theorem compiler_spec : forall s t, compiler @ s ==> t <-> exists v, interp @ s ==> v /\ mix @ v ==> t.
Proof.
  intros s t; rewrite compiler_is_composition; split; intros H.
  - inv_out H. match goal with H : eval (Fk (Fk _ _) _) _ |- _ =>
      destruct (eval_pair_inv _ _ _ H) as [a [c [Ha [Hc Hw]]]] end.
    inv_out Ha; eauto.
  - destruct H as [v [Hv Ht]]. apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; eassumption.
Qed.

(** Second projection: the compiled program agrees with the interpreter, for every source. *)
Theorem second_projection : forall s t, compiler @ s ==> t -> forall d x, interp @ s @r d ==> x <-> t @ d ==> x.
Proof.
  intros s t H; destruct (proj1 (compiler_spec s t) H) as [v [Hv Ht]]; exact (first_projection _ _ _ _ Hv Ht).
Qed.

(** Third projection: [cogen @ p] is [mix @ (mix o p)], and at [interp] it is the compiler. *)
Theorem cogen_spec : forall p t, cogen @ p ==> t <-> mix @ (mix 'C p) ==> t.
Proof.
  intros p t; rewrite cogen_is_composition; split; intros H.
  - inv_out H. match goal with H : eval (Fk (Fk _ _) _) _ |- _ =>
      destruct (eval_pair_inv _ _ _ H) as [a [c [Ha [Hc Hw]]]] end.
    inv_out Ha. pose proof (eval_deterministic _ _ Hc _ (c_gen_eval p)) as ->; exact Hw.
  - apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; [apply c_gen_eval|exact H].
Qed.

Theorem third_projection : forall t, cogen @ interp ==> t -> forall s t', t @ s ==> t' ->
  forall d x, interp @ s @r d ==> x <-> t' @ d ==> x.
Proof.
  intros t H s t' Ht'. pose proof (eval_deterministic _ _ H _ cogen_interp) as ->.
  apply second_projection, Ht'.
Qed.

(** On the example. *)
Theorem target_agrees : forall d x, interp @ source @r d ==> x <-> target @ d ==> x.
Proof. apply second_projection, compiler_source. Qed.
