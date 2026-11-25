(** * Futamura probe 6, part C: partial evaluation.

    Barry's statement: find a program [partial_eval] such that, whenever
    [p @ (s * d) => v] and [partial_eval @ p @r s => q], then
    [q @ d => v].

    [partial_eval p s = mix3 (S2[K1 p, pair s])].  The tree
    [S2[K1 p, pairv s]] is [\d. p (s * d)], and [mix3] preserves every
    application of its argument ([mix3_preserves_applications]). *)

From Stdlib Require Import String List.
From BigStep Require Import tree typing functions fut_mix fut5_mix.
From BigStep Require Import fut6_mix fut6_sound2.
Open Scope string_scope.
Set Default Proof Using "Type".

Definition partial_eval : Combination := Eval cbn -[mix3 pair_comb] in to_tree
  (star "p" (star "s" (Val mix3 @@ ''S2[''K1 (Ref "p"), op pair_comb @@ Ref "s"]))).

Theorem partial_eval_concrete : concreteb partial_eval = true. Proof. vm_compute; reflexivity. Qed.

Local Opaque mix3 pair_comb.

Lemma partial_eval_iff : forall p s q, partial_eval @ p @r s ==> q <-> mix3 @ 'S2['K1 p, pairv s] ==> q.
Proof.
  intros p s q; pose proof (pair_eval s) as Hp; split; intros H.
  - unfold partial_eval in H. crunch.
  - unfold partial_eval. ev2.
Qed.

(** [S2[K1 p, pairv s] @ d] computes [p @ (s '* d)]. *)
Lemma staged_iff : forall p s d v, 'S2['K1 p, pairv s] @ d ==> v <-> p @ (s '* d) ==> v.
Proof.
  intros p s d v; split; intros H.
  - destruct (s2_inv _ _ _ _ H) as [p1 [q1 [Hp1 [Hq1 H1]]]]; inv_out Hp1.
    pose proof (eval_deterministic _ _ Hq1 _ (pairv_apply s d)) as ->; exact H1.
  - apply eval_s; eapply eval_appl; [apply eval_k|]. eapply eval_appr; [apply pairv_apply|exact H].
Qed.

Theorem partial_eval_correct : forall p s d v q,
  p @ (s '* d) ==> v -> partial_eval @ p @r s ==> q -> q @ d ==> v.
Proof.
  intros p s d v q Hv Hq. apply partial_eval_iff, mix3_preserves_applications in Hq.
  apply Hq, staged_iff, Hv.
Qed.

Theorem partial_eval_complete : forall p s d v q,
  partial_eval @ p @r s ==> q -> q @ d ==> v -> p @ (s '* d) ==> v.
Proof.
  intros p s d v q Hq Hd. apply partial_eval_iff, mix3_preserves_applications in Hq.
  apply staged_iff, Hq, Hd.
Qed.
