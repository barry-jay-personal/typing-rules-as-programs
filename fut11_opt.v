(** * Futamura probe 11, part E: the members of Optimise.

    [opt_by o = tagged[wait2[opt_bodyO, tp OP, o], optimise_nm]] for a
    concrete rewrite [o].  Applied to an untagged program [x] it gives
    [o @ x]; at a function [tagged[c, Fk fun_nm r]] it rewrites [c] by
    [o] and installs the result only if it is concrete and still in the
    function type; at every other tag it gives its argument.

    - [opt_by_typed]: [opt_by o : Optimise] for every concrete [o];
    - [opt_by_optimiser]: if [o] is an optimiser then so is [opt_by o];
    - [optimise_keeps_fun_type]: members of Optimise keep function types;
    - [Optimise_no_app_concrete]: Optimise has no type application at a
      concrete type, so nothing is promised of untagged programs;
    - [opt_branch_statrec_typed], [opt_branch_statrec_optimiser]: the constructors
      [opt_by (branch_statrec R)], one for each set [R] of MIX rules. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing
  paper_ontology fun_ontology fut7_opt fut8_crux.
From BigStep Require Import fut11_walk fut11_sound3 fut11_carrier fut11_ontology.
Set Default Proof Using "Type".

Local Notation OP := optimise_ontology.
Local Opaque opt_bodyO fg_prog is_concrete isK get_tagged get_par get_l get_r equal guard_prog fun_elimO.

Definition opt_by (o : Combination) : Combination := 'tagged[optimise_carrier (tp OP) o, optimise_nm].

(** ** What a member computes *)

Theorem opt_by_untagged : forall o x y, tag_of x = None -> o @ x ==> y -> opt_by o @ x ==> y.
Proof.
  intros o x y Hx Hy; unfold opt_by, optimise_carrier; apply tagged_eval, wait2_eval.
  apply opt_bodyO_fwd_untagged; assumption.
Qed.

Theorem opt_by_other_tag : forall o c n, par_of fun_nm n = None -> opt_by o @ 'tagged[c, n] ==> 'tagged[c, n].
Proof.
  intros o c n Hn; unfold opt_by, optimise_carrier; apply tagged_eval, wait2_eval, opt_bodyO_fwd_tag, Hn.
Qed.

Theorem opt_by_rewrites : forall o c r c', o @ c ==> c' -> concreteb c' = true ->
  fun_guard r (tp OP) @ c' ==> 'K ->
  opt_by o @ 'tagged[c, Fk fun_nm r] ==> 'tagged[c', Fk fun_nm r].
Proof.
  intros o c r c' Hm Hc Hg; unfold opt_by, optimise_carrier; apply tagged_eval, wait2_eval, opt_bodyO_fwd_fun.
  apply wait2_eval_inv in Hg.
  pose proof (opt_fnO_fwd (tp OP) o r c (Fk fun_nm r) ('tagged[c, Fk fun_nm r]) c' 'K Hm Hg) as H.
  rewrite Hc in H; exact H.
Qed.

Theorem opt_by_refuses : forall o c r c' g, o @ c ==> c' -> fg_prog @ r @r tp OP @r c' ==> g ->
  concreteb c' && is_Kb g = false -> opt_by o @ 'tagged[c, Fk fun_nm r] ==> 'tagged[c, Fk fun_nm r].
Proof.
  intros o c r c' g Hm Hg Hb; unfold opt_by, optimise_carrier; apply tagged_eval, wait2_eval, opt_bodyO_fwd_fun.
  pose proof (opt_fnO_fwd (tp OP) o r c (Fk fun_nm r) ('tagged[c, Fk fun_nm r]) c' g Hm Hg) as H.
  rewrite Hb in H; exact H.
Qed.

(** ** Members are typed, and keep function types *)

Theorem opt_by_typed : forall o, concreteb o = true -> infer OP @ opt_by o ==> Sm Optimise.
Proof.
  intros o Ho; unfold opt_by, Optimise; eapply infer_tag;
    [reflexivity|apply concrete_is_self_typed, optimise_carrier_concrete, Ho|apply OP_optim|].
  eapply app2; [apply guard_of_pair|]. apply wait_eval, guard_prog_hit, Ho.
Qed.

Theorem optimise_keeps_fun_type : forall u v w A B,
  infer OP @ u ==> Sm Optimise -> infer OP @ v ==> Sm (Fun A B) -> u @ v ==> w -> infer OP @ w ==> Sm (Fun A B).
Proof.
  intros u v w A B Hu Hv Hw.
  exact (tp_sound OP optimise_ontology_sound u v w Optimise (Fun A B) (Fun A B) Hu Hv (Optimise_app_Fun A B) Hw).
Qed.

Theorem Optimise_no_app_concrete : forall U V, concreteb U = true -> ~ tp OP @ Optimise @r U ==> Sm V.
Proof.
  intros U V HU H; destruct (Optimise_app_inv U V H) as [_ [r ->]]. cbn in HU; discriminate HU.
Qed.

(** ** Members built from optimisers are optimisers *)

Theorem opt_by_optimiser : forall o, optimiser o -> optimiser (opt_by o).
Proof.
  intros o Ho p q u v H; unfold opt_by in H; apply tagged_app_iff in H.
  destruct (optimise_carrier_inv _ _ _ _ H) as [->|[[_ Hq]|[c [r [c2 [-> [Hm [_ [_ ->]]]]]]]]];
    [tauto|exact (Ho _ _ u v Hq)|].
  rewrite !tagged_app_iff; exact (Ho _ _ u v Hm).
Qed.

(** ** The constructors: one for each set of MIX rules *)

Definition opt_branch_statrec (R : rules) : Combination := opt_by (branch_statrec R).

Theorem opt_branch_statrec_typed : forall R, infer OP @ opt_branch_statrec R ==> Sm Optimise.
Proof. intros R; apply opt_by_typed, branch_statrec_concrete. Qed.

Theorem opt_branch_statrec_optimiser : forall R, optimiser (opt_branch_statrec R).
Proof. intros R; apply opt_by_optimiser, branch_statrec_optimiser. Qed.
