(** * Futamura probe 8, part 1: the crux.

    How does the earlier report decide that a tagged value has a function
    type?  By the guard of the function family, which reads the TYPE OF
    THE CARRIER, not only the name:

      tagged[c, fun_tag[code A, code B]] : Fun A B
        iff  the name is concrete, and  c : F  and  F # A ==> Sm B  for some F.

    ([fun_tag_typed_iff]).  So the answer to the crux is (b): rewriting the
    carrier by an optimiser keeps every application of the tagged value
    ([tagged_app_iff]), but it keeps the function type only if the new
    carrier passes the guard again.  [mix] can fail this
    ([mix_loses_fun_type]: a value of [Fun Lf Lf] whose mixed carrier
    holds a bare label, so the rewritten tag has no type).  A sufficient
    condition is the restriction TMIX of typing-mix.tex
    ([tmix_keeps_fun_type]), and another, checkable at run time when the
    ontology's type application is at hand, is that the new carrier is
    concrete and passes the guard ([concrete_carrier_fun_type]). *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates
  self_typing paper_ontology fun_ontology fut_mix fut_mix_sound3 fut_tmix fut2_check.
Set Default Proof Using "Type".

Local Notation FO := fun_ontology.
Ltac by_run8 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** ** Applying a tag applies its carrier *)

Theorem tagged_app_iff : forall c n x v, 'tagged[c,n] @ x ==> v <-> c @ x ==> v.
Proof.
  intros c n x v; split; intro H; [|apply tagged_eval, H].
  destruct (eval_evaln _ _ H) as [k Hk].
  destruct (evaln_tagged_inv _ _ _ _ _ Hk) as [j [_ Hj]]; exact (evaln_eval _ _ _ Hj).
Qed.

(** ** Membership of a function type reads the carrier's type *)

Section FunMembership.
Variable O : Combination.
Hypothesis HF : forall r, O @ Fk fun_nm r @r tp O ==> Sm (fun_D r (tp O)).

Theorem fun_tag_typed_iff : forall c A B,
  infer O @ lam c A B ==> Sm (Fun A B) <->
  concreteb (fun_tag (code A) (code B)) = true /\
  exists F, infer O @ c ==> Sm F /\ tp O @ F @r A ==> Sm B.
Proof using HF.
  intros c A B; unfold lam, Fun; split.
  - intro H; apply infer_inv in H; inversion H; subst;
      [|match goal with E : tag_of _ = None |- _ => cbn in E; discriminate E end].
    unfold fun_tag in *.
    match goal with Hc : infer O @ c ==> Sm ?F0, HD : O @ _ @r tp O ==> Sm ?D0,
                    HG : guard_of @ ?D0 @r ?F0 ==> 'K |- _ =>
      split; [apply BigStep.glam.fun_tag_concrete; apply code_concrete|exists F0; split; [exact Hc|]];
      pose proof (eval_deterministic _ _ HD _ (HF _)) as E0; inversion E0; subst D0;
      destruct (app2_inv _ _ _ _ HG) as [g [Hg HG']];
      pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as E1; subst g;
      destruct (fun_guard_inv _ _ _ HG') as [A' [B' [HA [HB HT]]]];
      cbn [left_of right_of] in HA, HB; rewrite decode_code in HA, HB;
      inversion HA; inversion HB; subst; exact HT end.
  - intros [Hn [F [Hc HT]]].
    eapply infer_tag; [exact Hc|apply HF|].
    eapply app2; [apply guard_of_pair|apply fun_guard_hit, HT].
Qed.

(** A concrete carrier is its own type, so its membership is decided by
    the type application alone. *)
Corollary concrete_carrier_fun_type : forall c A B,
  concreteb (fun_tag (code A) (code B)) = true -> concreteb c = true ->
  tp O @ c @r A ==> Sm B -> infer O @ lam c A B ==> Sm (Fun A B).
Proof using HF.
  intros c A B Hn Hc HT; apply fun_tag_typed_iff; split; [exact Hn|].
  exists c; split; [apply concrete_is_self_typed, Hc|exact HT].
Qed.

(** TMIX (typing-mix.tex) is a sufficient condition: it keeps the type
    application of a head, which is what the guard asks of a carrier. *)
Hypothesis HS : ontology_sound O.

Theorem tmix_keeps_fun_type : forall c c' A B,
  TMIX O c c' -> infer O @ lam c A B ==> Sm (Fun A B) -> infer O @ lam c' A B ==> Sm (Fun A B).
Proof using HF HS.
  intros c c' A B Hm H; apply fun_tag_typed_iff in H; destruct H as [Hn [F [Hc HT]]].
  destruct (tmix_head_types O HS c c' Hm F A B Hc HT) as [F' [Hc' HT']].
  apply fun_tag_typed_iff; split; [exact Hn|exists F'; split; assumption].
Qed.
End FunMembership.

Theorem fun_tag_typed_iff_FO : forall c A B,
  infer FO @ lam c A B ==> Sm (Fun A B) <->
  concreteb (fun_tag (code A) (code B)) = true /\
  exists F, infer FO @ c ==> Sm F /\ tp FO @ F @r A ==> Sm B.
Proof. apply fun_tag_typed_iff, FO_fun. Qed.

(** ** Without a condition, mix loses the function type

    [ex_branch = triage[Lf, S2[K1 (S1 K), K1 (K1 bool_nm)], Lf]] (from
    fut2_check.v) has type [Fun Lf Lf] as a lambda: its type is itself
    and at a leaf it gives the leaf.  [mix] computes the static
    application in the unvisited branch, which is the bare label [Bool];
    the new carrier has no type, so neither has the rewritten tag, though
    both tags give the same result at every argument. *)
Definition lam_branch : Combination := lam ex_branch Lf Lf.
Definition lam_branch' : Combination := lam ('triage[Lf, 'K1 Bool, Lf]) Lf Lf.

Theorem mix_loses_fun_type :
  infer FO @ lam_branch ==> Sm (Fun Lf Lf) /\
  mix @ ex_branch ==> 'triage[Lf, 'K1 Bool, Lf] /\
  (forall x v, lam_branch @ x ==> v <-> lam_branch' @ x ==> v) /\
  infer FO @ lam_branch' ==> Lf.
Proof.
  split; [by_run8|split; [exact (proj1 (proj2 mix_unvisited_branch_untyped))|split]].
  - intros x v; unfold lam_branch, lam_branch', lam; rewrite !tagged_app_iff.
    exact (mix_preserves_applications _ _ (proj1 (proj2 mix_unvisited_branch_untyped)) x v).
  - by_run8.
Qed.

Corollary mix_rewrite_untyped : forall T, ~ infer FO @ lam_branch' ==> Sm T.
Proof.
  intros T H; pose proof (eval_deterministic _ _ H _ (proj2 (proj2 (proj2 mix_loses_fun_type)))); discriminate.
Qed.
