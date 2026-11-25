(** * Futamura probe 11, part F: are the members of Optimise typed optimisers?

    Barry (2026-11-24): yes to rewriting untagged programs; "perhaps this
    means that type application of Optimise must preserve behaviour of
    type application of the argument".  That is [app_typed] (fut9_typed.v):
    whenever [p : Tp] and [Tp # U ==> Sm V], the result [q] has a type
    [Tq] with [Tq # U ==> Sm V].

    - [opt_by_typed_optimiser]: [opt_by o] is a typed optimiser exactly
      when its untagged rewrites are; at function tags the check keeps the
      type itself, and other tags are unchanged.
    - [opt_branch_statrec_mix_not_typed]: [opt_branch_statrec R_mix] is not a typed optimiser
      (the untagged [ex_branch] of fut9_typed.v loses its type). *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing
  paper_ontology fun_ontology fut_mix fut_mix_sound3 fut_tmix fut2_check fut7_opt fut8_crux fut9_typed.
From BigStep Require Import fut11_walk fut11_sound3 fut11_rules fut11_carrier fut11_ontology fut11_opt.
Set Default Proof Using "Type".

Local Notation OP := optimise_ontology.
Local Opaque opt_bodyO fg_prog is_concrete isK get_tagged get_par get_l get_r equal guard_prog fun_elimO.
Ltac by_run11 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** At a function tag, the checked rewrite has the type of the original. *)
Lemma fun_tag_rewrite_typed : forall c r c2 Tp, infer OP @ 'tagged[c, Fk fun_nm r] ==> Sm Tp ->
  concreteb c2 = true -> fun_guard r (tp OP) @ c2 ==> 'K -> infer OP @ 'tagged[c2, Fk fun_nm r] ==> Sm Tp.
Proof.
  intros c r c2 Tp Hv Hc2 Hg.
  apply infer_inv in Hv; inversion Hv; subst;
    [|match goal with E : tag_of _ = None |- _ => cbn in E; discriminate E end].
  eapply infer_tag; [assumption|apply concrete_is_self_typed, Hc2|apply OP_fun|].
  eapply app2; [apply guard_of_pair|exact Hg].
Qed.

Theorem opt_by_typed_optimiser : forall o, optimiser o ->
  (forall p q, tag_of p = None -> o @ p ==> q -> app_typed OP p q) -> typed_optimiser OP (opt_by o).
Proof.
  intros o Ho Hu; split; [apply opt_by_optimiser, Ho|].
  intros p q H; unfold opt_by in H; apply tagged_app_iff in H.
  destruct (optimise_carrier_inv _ _ _ _ H) as [->|[[Hp Hq]|[c [r [c2 [-> [_ [Hc2 [Hg ->]]]]]]]]].
  - intros Tp U V HTp HU; exists Tp; split; assumption.
  - exact (Hu p q Hp Hq).
  - intros Tp U V HTp HU; exists Tp; split; [|exact HU].
    exact (fun_tag_rewrite_typed c r c2 Tp HTp Hc2 Hg).
Qed.

(** Conversely, a typed optimiser [opt_by o] has typed untagged rewrites. *)
Theorem opt_by_typed_optimiser_inv : forall o, typed_optimiser OP (opt_by o) ->
  forall p q, tag_of p = None -> o @ p ==> q -> app_typed OP p q.
Proof.
  intros o [_ H] p q Hp Hq; apply H, opt_by_untagged; assumption.
Qed.

(** ** walk R_mix is not typed at untagged programs *)

Lemma ex_branch_typed_OP : infer OP @ ex_branch ==> Sm ex_branch.
Proof. apply concrete_is_self_typed; vm_compute; reflexivity. Qed.

Lemma ex_branch_app_OP : tp OP @ ex_branch @r Lf ==> Sm Lf.
Proof. by_run11. Qed.

Lemma ex_branch'_untyped_OP : forall T, ~ infer OP @ ex_branch' ==> Sm T.
Proof.
  intros T H; assert (H0 : infer OP @ ex_branch' ==> Lf) by by_run11.
  pose proof (eval_deterministic _ _ H _ H0); discriminate.
Qed.

Theorem opt_branch_statrec_mix_ex_branch : opt_branch_statrec R_mix @ ex_branch ==> ex_branch'.
Proof.
  unfold opt_branch_statrec; apply opt_by_untagged; [reflexivity|].
  apply branch_statrec_mix, (proj1 (proj2 mix_unvisited_branch_untyped)).
Qed.

Theorem opt_branch_statrec_mix_not_typed : ~ typed_optimiser OP (opt_branch_statrec R_mix).
Proof.
  intros [_ H]. destruct (H _ _ opt_branch_statrec_mix_ex_branch _ _ _ ex_branch_typed_OP ex_branch_app_OP) as [Tq [Hq _]].
  exact (ex_branch'_untyped_OP Tq Hq).
Qed.
