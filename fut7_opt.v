(** * Futamura probe 7: optimisers.

    Barry (2026-11-23): optimisation can only preserve extensional
    behaviour.  With termination suspended, a program [opt] is an
    optimiser if, whenever [opt @ p ==> q], [p] and [q] give the same
    result at every argument.  [mix] and [mix3] are optimisers, and so is
    the identity.  The total version, where [opt @ p] must also
    terminate whenever [p @ u] does, fails for both: a static application
    that diverges, in a branch that is never taken, stops the bwalk. *)

From Stdlib Require Import String List.
From BigStep Require Import tree typing fut_mix fut_mix_sound3 fut5_mix fut6_mix fut6_sound2.
Set Default Proof Using "Type".

Definition optimiser (opt : Combination) : Prop :=
  forall p q u v, opt @ p ==> q -> (p @ u ==> v <-> q @ u ==> v).

Theorem mix_optimiser : optimiser mix.
Proof. intros p q u v H; exact (mix_preserves_applications p q H u v). Qed.

Theorem mix3_optimiser : optimiser mix3.
Proof. intros p q u v H; exact (mix3_preserves_applications p q H u v). Qed.

Theorem identity_optimiser : optimiser 'I.
Proof.
  intros p q u v H. pose proof (eval_deterministic _ _ H _ (I_eval p)) as ->. tauto.
Qed.

(** ** The total version fails *)

Definition total_optimiser (opt : Combination) : Prop :=
  forall p u v, p @ u ==> v -> opt @ p @r u ==> v.

(** [I'] behaves as [I] but is another tree, so [a = S2[I,I']] is not
    [self_apply], and [a @ a] diverges. *)
Definition I' : Combination := 'S2['K, Lf].
Definition a_loop : Combination := 'S2['I, I'].

Lemma I'_eval : forall x, I' @ x ==> x.
Proof. intros x; unfold I'; evaluate. Qed.

Lemma a_loop_not_self_apply : a_loop <> self_apply.
Proof. discriminate. Qed.

Lemma a_loop_diverges : forall v, ~ a_loop @ a_loop ==> v.
Proof.
  intros v H.
  assert (G : forall e w, e ==> w ->
    e = a_loop @ a_loop \/
    e = Fk (Fk (Sm 'I) (Sm a_loop)) (Fk (Sm I') (Sm a_loop)) \/
    e = Fk (Sm a_loop) (Fk (Sm I') (Sm a_loop)) -> False).
  { intros e w He; induction He; intros [E|[E|E]]; try discriminate E.
    - (* eval_appl at the second form *)
      inversion E; subst.
      pose proof (eval_deterministic _ _ He1 _ (I_eval a_loop)) as ->.
      apply IHHe2; right; right; reflexivity.
    - (* eval_appr at the third form *)
      inversion E; subst.
      pose proof (eval_deterministic _ _ He1 _ (I'_eval a_loop)) as ->.
      apply IHHe2; left; reflexivity.
    - (* eval_s at the first form *)
      inversion E; subst. apply IHHe; right; left; reflexivity. }
  exact (G _ _ H (or_introl eq_refl)).
Qed.

Definition p_loop : Combination := 'triage[Lf, 'S2['K1 a_loop, 'K1 a_loop], Lf].

Lemma p_loop_leaf : p_loop @ Lf ==> Lf.
Proof. unfold p_loop; apply eval_leaf. Qed.

Lemma mix3_p_loop_diverges : forall q, ~ mix3 @ p_loop ==> q.
Proof.
  intros q H. apply mix3_sound_eval in H. unfold p_loop in H.
  inversion H; subst.
  match goal with Hm : MIX3 ('S2['K1 a_loop, 'K1 a_loop]) _ |- _ => inversion Hm; subst end.
  repeat match goal with Hk : MIX3 ('K1 a_loop) _ |- _ => inversion Hk; subst; clear Hk end.
  match goal with Hs : SIMP3 _ _ _ |- _ => inversion Hs; subst end;
    try discriminate;
    try (match goal with Hc : a_loop @ a_loop ==> _ |- _ => exact (a_loop_diverges _ Hc) end);
    try (match goal with Hn : a_loop <> self_apply |- _ => idtac end);
    try (cbn in *; discriminate);
    try (unfold pairv in *; discriminate).
Qed.

Lemma mix_p_loop_diverges : forall q, ~ mix @ p_loop ==> q.
Proof.
  intros q H. apply mix_iff_spec in H. unfold p_loop in H.
  inversion H; subst.
  match goal with Hm : MIX ('S2['K1 a_loop, 'K1 a_loop]) _ |- _ => inversion Hm; subst end.
  repeat match goal with Hk : MIX ('K1 a_loop) _ |- _ => inversion Hk; subst; clear Hk end.
  match goal with Hs : SIMP _ _ _ |- _ => inversion Hs; subst end;
    try discriminate;
    try (match goal with Hc : a_loop @ a_loop ==> _ |- _ => exact (a_loop_diverges _ Hc) end);
    try (cbn in *; discriminate).
Qed.

Lemma app_r_inv : forall opt p u v, opt @ p @r u ==> v -> exists q, opt @ p ==> q.
Proof. intros opt p u v H; inversion H; subst; eexists; eassumption. Qed.

Theorem mix3_not_total : ~ total_optimiser mix3.
Proof.
  intros T. destruct (app_r_inv _ _ _ _ (T _ _ _ p_loop_leaf)) as [q Hq].
  exact (mix3_p_loop_diverges q Hq).
Qed.

Theorem mix_not_total : ~ total_optimiser mix.
Proof.
  intros T. destruct (app_r_inv _ _ _ _ (T _ _ _ p_loop_leaf)) as [q Hq].
  exact (mix_p_loop_diverges q Hq).
Qed.






