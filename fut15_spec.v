(** * Futamura probe 15, part A: a typed specialiser.

    Barry (2026-11-24): "do 1 and 2 in a probe".  The specialiser takes
    an optimiser and a constructor of function types as parameters:

      spec = \o.\m.\p.\s. o (m (p s))

    [o : Optimise] chooses the rules; [m = mk_fun[A,B]] tags the value of
    [p s] as a function of type [A --> B], so that [Optimise] types it.
    [typed_spec] holds neither, so it is concrete and is its own type. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing rows identifiers booleans functions fut_mix fut7_opt fut8_crux.
Open Scope string_scope.
Set Default Proof Using "Type".

Definition typed_spec : Combination := Eval cbv in to_tree
  (star "o" (star "m" (star "p" (star "s" (Ref "o" @@ (Ref "m" @@ (Ref "p" @@ Ref "s"))))))).

Theorem typed_spec_concrete : concreteb typed_spec = true. Proof. vm_compute; reflexivity. Qed.

Lemma typed_spec_iff : forall o m p s w, typed_spec @ o @r m @r p @r s ==> w <->
  exists x y, p @ s ==> x /\ m @ x ==> y /\ o @ y ==> w.
Proof.
  intros o m p s w; split.
  - intro H; unfold typed_spec in H; crunch; eauto 7.
  - intros [x [y [Hx [Hy Hw]]]]; unfold typed_spec; ev2.
Qed.

Lemma mk_fun_eval : forall A B f, mk_fun A B @ f ==> lam f A B.
Proof. intros A B f; unfold mk_fun, lam; apply tagged_eval, tagger_eval. Qed.

(** Correctness: the specialised program computes as the original. *)
Theorem typed_spec_correct : forall o A B p s t d v, optimiser o ->
  typed_spec @ o @r mk_fun A B @r p @r s ==> t -> (t @ d ==> v <-> p @ s @r d ==> v).
Proof.
  intros o A B p s t d v Ho Ht. apply typed_spec_iff in Ht as [x [y [Hx [Hy Ht]]]].
  pose proof (eval_deterministic _ _ Hy _ (mk_fun_eval A B x)) as ->.
  rewrite <- (Ho _ _ d v Ht). unfold lam; rewrite tagged_app_iff. split; intro H.
  - eapply eval_appl; [exact Hx|exact H].
  - destruct (appl_inv _ _ _ _ H) as [x' [Hx' H']]. rewrite (eval_deterministic _ _ Hx _ Hx'); exact H'.
Qed.
