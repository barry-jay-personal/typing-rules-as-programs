(** * Dependent functions by syntactic forms (2026-12-01).
    A carrier gets a Pi type only by being built from recognised forms,
    each with a typing rule proved sound once: constants (K), the identity
    (I), the dependent S, boolean elimination (pick), and values typed by
    the companion. *)
From Stdlib Require Import String List Bool Arith Lia.
From BigStep Require Import tree typing soundness paper_ontology booleans functions identifiers.
From Meta Require Import m13 m14 m15 m16 m17.
From Meta Require m1 m2.
Local Notation PO := paper_ontology.

Inductive DF : Combination -> Ty -> Prop :=
| DF_base : forall v T, infer PO @ v ==> Sm T -> DF v (base T)
| DF_K : forall Y A T, DF Y T -> DF ('K1 Y) (TPi A (fun _ => T))
| DF_K_all : forall Y G, (forall P, DF Y (G (Sm P))) -> DF ('K1 Y) (TAll G)
| DF_I : forall A, DF 'I (TPi A (fun x => A))
| DF_S : forall g h A B C,
    DF g (TPi A (fun x => TPi (B x) (C x))) -> DF h (TPi A B) -> (forall x, respects (C x)) ->
    DF ('S2[g, h]) (TPi A (fun x => C x (Fk (Sm h) x)))
| DF_pick : forall a b A B, infer PO @ a ==> Sm A -> infer PO @ b ==> Sm B ->
    DF (m2.pickab a b) (TPi (base Bool) (fun c => TFrz (Fk c (Sm (A '* B))))).

(** Each form's rule is sound. *)
Theorem DF_sound : forall v T, DF v T -> has v T.
Proof.
  intros v T H; induction H as [v T H|Y A T H IH|Y G H IH|A|g h A B C Hg IHg Hh IHh HC|a b A B Ha Hb].
  - apply has_base, H.
  - intros a _ w Hw. pose proof (eval_deterministic _ _ Hw _ (eval_k _ _)) as ->. exact IH.
  - intros a w Hw. pose proof (eval_deterministic _ _ Hw _ (eval_k _ _)) as ->. apply IH.
  - intros a Ha w Hw. pose proof (eval_deterministic _ _ Hw _ (I_eval a)) as ->. exact Ha.
  - intros a Ha w Hw.
    destruct (eval_evaln _ _ Hw) as [k Hk].
    destruct (evaln_S2_inv _ _ _ _ _ Hk) as [j [p [q [_ [Hp [Hq Hpq]]]]]].
    apply evaln_eval in Hp; apply evaln_eval in Hq; apply evaln_eval in Hpq.
    pose proof (IHg a Ha p Hp) as Hp'. pose proof (IHh a Ha q Hq) as Hq'.
    pose proof (Hp' q Hq' w Hpq) as Hw'.
    exact (proj2 (HC (Sm a) (Fk (Sm h) (Sm a)) q Hq w) Hw').
  - intros c Hc w Hw. apply has_base in Hc. destruct (m1.bool_values _ Hc) as [-> | ->].
    + pose proof (eval_deterministic _ _ Hw _ (m2.pick_tt a b)) as ->.
      exists A; split; [eapply eval_pair; [apply eval_val|apply eval_val|apply tt_pair]|exact Ha].
    + pose proof (eval_deterministic _ _ Hw _ (m2.pick_ff a b)) as ->.
      exists B; split; [eapply eval_pair; [apply eval_val|apply eval_val|apply ff_pair]|exact Hb].
Qed.

(** ** Examples by forms *)
(** refl = K1 I : Eq x x, the constant form applied to the identity form. *)
Theorem refl_by_forms : forall x, DF ('K1 'I) (Eq x x).
Proof. intros x. unfold Eq, Arrow. apply DF_K_all; intros P. apply DF_I. Qed.

(** pick, by the boolean-elimination form. *)
Theorem pick_by_forms : forall a b A B, infer PO @ a ==> Sm A -> infer PO @ b ==> Sm B ->
  DF (m2.pickab a b) (TPi (base Bool) (pickF A B)).
Proof. intros; apply DF_pick; assumption. Qed.


Print Assumptions DF_sound.

