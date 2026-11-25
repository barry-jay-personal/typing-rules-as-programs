(** * Futamura probe 8, part 3: the optimiser [opt_fun].

    [opt_fun = tagged[wait[opt_body, tp OO], optim_nm]] (OO =
    [optim_ontology]).  At a tag [tagged[c, Fk fun_nm r]] it computes
    [c' = mix3 @ c] and gives [tagged[c', Fk fun_nm r]] when [c'] is
    concrete and the function guard admits it; at every other value, and
    when the check fails, it gives its argument.

    - [opt_fun_optimiser]: an optimiser in the sense of fut7_opt.v;
    - [opt_fun_typed]: [opt_fun : Optimisation];
    - [optimisation_preserves_typing], [opt_fun_keeps_fun_type]: the
      soundness obligation for applications of members of Optimisation;
    - [opt_fun_rewrites], [opt_fun_other]: what it computes. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing
  paper_ontology fun_ontology fut6_mix fut6_sound2 fut7_opt.
From BigStep Require Import fut8_crux fut8_ontology.
Set Default Proof Using "Type".

Local Notation OO := optim_ontology.
Local Opaque opt_body mix3 fg_prog is_concrete isK get_tagged get_par get_l get_r equal.

Definition opt_fun : Combination := 'tagged[optim_carrier (tp OO), optim_nm].

Lemma optim_carrier_concrete : concreteb (optim_carrier (tp OO)) = true.
Proof. vm_compute; reflexivity. Qed.

(** ** opt_fun is an optimiser *)

Theorem opt_fun_optimiser : optimiser opt_fun.
Proof.
  intros p q u v H; unfold opt_fun in H; apply tagged_app_iff in H.
  destruct (optim_carrier_inv _ _ _ H) as [->|[c [r [c2 [-> [Hm [_ [_ ->]]]]]]]]; [tauto|].
  rewrite !tagged_app_iff; exact (mix3_preserves_applications _ _ Hm u v).
Qed.

(** ** opt_fun has type Optimisation *)

Theorem opt_fun_typed : infer OO @ opt_fun ==> Sm Optimisation.
Proof.
  unfold opt_fun, Optimisation; eapply infer_tag;
    [reflexivity|apply concrete_is_self_typed, optim_carrier_concrete|apply OO_optim|].
  eapply app2; [apply guard_of_pair|].
  pose proof (guard1_spec (optim_carrier (tp OO)) (optim_carrier (tp OO))) as E.
  destruct (combination_eq_dec _ _) as [_|]; [exact E|congruence].
Qed.

(** ** Applications of members of Optimisation keep types *)

Theorem optimisation_preserves_typing : forall u v w U,
  infer OO @ u ==> Sm Optimisation -> infer OO @ v ==> Sm U -> u @ v ==> w -> infer OO @ w ==> Sm U.
Proof.
  intros u v w U Hu Hv Hw.
  exact (tp_sound OO optim_ontology_sound u v w Optimisation U U Hu Hv (Optimisation_app U) Hw).
Qed.

Corollary optimisation_keeps_fun_type : forall u v w A B,
  infer OO @ u ==> Sm Optimisation -> infer OO @ v ==> Sm (Fun A B) -> u @ v ==> w ->
  infer OO @ w ==> Sm (Fun A B).
Proof. intros u v w A B; apply optimisation_preserves_typing. Qed.

Corollary opt_fun_keeps_fun_type : forall v w A B,
  infer OO @ v ==> Sm (Fun A B) -> opt_fun @ v ==> w -> infer OO @ w ==> Sm (Fun A B).
Proof. intros v w A B; apply optimisation_keeps_fun_type, opt_fun_typed. Qed.

(** ** What opt_fun computes *)

Theorem opt_fun_other : forall x, (forall c r, x <> 'tagged[c, Fk fun_nm r]) -> opt_fun @ x ==> x.
Proof.
  intros x Hx; unfold opt_fun; apply tagged_eval, wait_eval, opt_body_fwd_other, Hx.
Qed.

Theorem opt_fun_rewrites : forall c r c', mix3 @ c ==> c' -> concreteb c' = true ->
  fun_guard r (tp OO) @ c' ==> 'K ->
  opt_fun @ 'tagged[c, Fk fun_nm r] ==> 'tagged[c', Fk fun_nm r].
Proof.
  intros c r c' Hm Hc Hg; unfold opt_fun; apply tagged_eval, wait_eval, opt_body_fwd_fun.
  apply wait2_eval_inv in Hg.
  pose proof (opt_fn_fwd (tp OO) r c (Fk fun_nm r) ('tagged[c, Fk fun_nm r]) c' 'K Hm Hg) as H.
  rewrite Hc in H; exact H.
Qed.

(** In terms of lambdas: a concrete rewritten carrier that still maps [A]
    to [B] is installed. *)
Corollary opt_fun_rewrites_lam : forall c c' A B, mix3 @ c ==> c' -> concreteb c' = true ->
  tp OO @ c' @r A ==> Sm B -> opt_fun @ lam c A B ==> lam c' A B.
Proof.
  intros c c' A B Hm Hc HT; unfold lam, fun_tag.
  apply opt_fun_rewrites; [exact Hm|exact Hc|apply fun_guard_hit, HT].
Qed.

(** When the rewritten carrier is not admitted, the value is left alone. *)
Theorem opt_fun_refuses : forall c r c' g, mix3 @ c ==> c' -> fg_prog @ r @r tp OO @r c' ==> g ->
  concreteb c' && is_Kb g = false -> opt_fun @ 'tagged[c, Fk fun_nm r] ==> 'tagged[c, Fk fun_nm r].
Proof.
  intros c r c' g Hm Hg Hb; unfold opt_fun; apply tagged_eval, wait_eval, opt_body_fwd_fun.
  pose proof (opt_fn_fwd (tp OO) r c (Fk fun_nm r) ('tagged[c, Fk fun_nm r]) c' g Hm Hg) as H.
  rewrite Hb in H; exact H.
Qed.
