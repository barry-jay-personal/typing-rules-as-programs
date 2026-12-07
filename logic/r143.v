(** * r143 (2026-12-07): consistency with atoms that have content.
    Section 13 (logic_paper.v) realizes no atom.  Here an atom P_i is interpreted
    by a judgement J i, it denotes the proof type Pf[J i], and a value realizes it
    when it is a proof of J i in the combined ontology of r141.  The induction on
    derivations is unchanged; falsity is still not derivable, and a realizer of
    an atom proves its judgement (combined_Pf_logically_sound). *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions booleans sums fun_ontology logic_paper.
From Reflect Require Import r98 r120 r141.
Open Scope string_scope.

Local Notation CO := combined_ontology.

Section Interp.
Variable J : nat -> Combination.

Fixpoint denoteP (p : form) : Combination :=
  match p with
  | Atm i => Pf (J i)
  | Top => Lf
  | Bot => Empty
  | And p q => denoteP p '* denoteP q
  | Or p q => Sum (denoteP p) (denoteP q)
  | Imp p q => Fun (denoteP p) (denoteP q)
  end.

Fixpoint realizesP (p : form) (v : Combination) : Prop :=
  match p with
  | Atm i => infer CO @ v ==> Sm (Pf (J i))
  | Bot => False
  | Top => v = Lf
  | And p q => exists a b, v = a '* b /\ realizesP p a /\ realizesP q b
  | Or p q => (exists a, v = inleft (denoteP p) (denoteP q) a /\ realizesP p a) \/
              (exists b, v = inright (denoteP p) (denoteP q) b /\ realizesP q b)
  | Imp p q => forall u, realizesP p u -> exists w, v @ u ==> w /\ realizesP q w
  end.

Local Opaque mk_fun mk_sum Fun Sum.

Theorem realizesP_K : forall p q, realizesP (Imp p (Imp q p)) (ax_K (denoteP p) (denoteP q)).
Proof.
  intros p q u Hu; eexists; split.
  - apply lam_eval; unfold axK_body; evf.
  - intros u' _; exists u; split; [apply lam_eval; evaluate|exact Hu].
Qed.

Theorem realizesP_S : forall p q r,
  realizesP (Imp (Imp p (Imp q r)) (Imp (Imp p q) (Imp p r))) (ax_S (denoteP p) (denoteP q) (denoteP r)).
Proof.
  intros p q r f Hf; eexists; split; [apply lam_eval; unfold axS_body; evf|].
  intros g Hg; eexists; split; [apply lam_eval; evf|].
  intros x Hx.
  destruct (Hf x Hx) as [h [Hh Hhr]]; destruct (Hg x Hx) as [b [Hb Hbr]]; destruct (Hhr b Hbr) as [c [Hc Hcr]].
  exists c; split; [apply lam_eval; evf|exact Hcr].
Qed.

Theorem realizesP_pair : forall p q, realizesP (Imp p (Imp q (And p q))) (ax_pair (denoteP p) (denoteP q)).
Proof.
  intros p q a Ha; eexists; split; [apply lam_eval; unfold axpair_body; evf|].
  intros b Hb; exists (a '* b); split; [apply lam_eval; evf|exists a, b; auto].
Qed.

Theorem realizesP_fst : forall p q, realizesP (Imp (And p q) p) (ax_fst (denoteP p) (denoteP q)).
Proof. intros p q v [a [b [-> [Ha _]]]]; exists a; split; [apply lam_eval, fst_pair|exact Ha]. Qed.
Theorem realizesP_snd : forall p q, realizesP (Imp (And p q) q) (ax_snd (denoteP p) (denoteP q)).
Proof. intros p q v [a [b [-> [_ Hb]]]]; exists b; split; [apply lam_eval, snd_pair|exact Hb]. Qed.

Theorem realizesP_left : forall p q, realizesP (Imp p (Or p q)) (ax_left (denoteP p) (denoteP q)).
Proof.
  intros p q a Ha; exists (inleft (denoteP p) (denoteP q) a); split; [apply lam_eval; unfold axleft_body, inleft; evf|].
  left; exists a; auto.
Qed.
Theorem realizesP_right : forall p q, realizesP (Imp q (Or p q)) (ax_right (denoteP p) (denoteP q)).
Proof.
  intros p q b Hb; exists (inright (denoteP p) (denoteP q) b); split; [apply lam_eval; unfold axright_body, inright; evf|].
  right; exists b; auto.
Qed.

Theorem realizesP_case : forall p q r,
  realizesP (Imp (Imp p r) (Imp (Imp q r) (Imp (Or p q) r))) (ax_case (denoteP p) (denoteP q) (denoteP r)).
Proof.
  intros p q r f Hf; eexists; split; [apply lam_eval; unfold axcase_body; evf|].
  intros g Hg; eexists; split; [apply lam_eval; evf|].
  intros s [[a [-> Ha]]|[b [-> Hb]]].
  - destruct (Hf a Ha) as [c [Hc Hcr]]; exists c; split; [|exact Hcr].
    apply lam_eval; unfold inleft; evf.
  - destruct (Hg b Hb) as [c [Hc Hcr]]; exists c; split; [|exact Hcr].
    apply lam_eval; unfold inright; evf.
Qed.

Theorem derivation_realizesP : forall p, derivable p -> exists e v, e ==> v /\ realizesP p v.
Proof.
  intros p D; induction D.
  - exists (Sm (ax_K (denoteP p) (denoteP q))); eexists; split; [apply eval_val|apply realizesP_K].
  - exists (Sm (ax_S (denoteP p) (denoteP q) (denoteP r))); eexists; split; [apply eval_val|apply realizesP_S].
  - exists (Sm (ax_pair (denoteP p) (denoteP q))); eexists; split; [apply eval_val|apply realizesP_pair].
  - exists (Sm (ax_fst (denoteP p) (denoteP q))); eexists; split; [apply eval_val|apply realizesP_fst].
  - exists (Sm (ax_snd (denoteP p) (denoteP q))); eexists; split; [apply eval_val|apply realizesP_snd].
  - exists (Sm (ax_left (denoteP p) (denoteP q))); eexists; split; [apply eval_val|apply realizesP_left].
  - exists (Sm (ax_right (denoteP p) (denoteP q))); eexists; split; [apply eval_val|apply realizesP_right].
  - exists (Sm (ax_case (denoteP p) (denoteP q) (denoteP r))); eexists; split; [apply eval_val|apply realizesP_case].
  - exists (Sm Lf), Lf; split; [apply eval_val|reflexivity].
  - exists (Sm (BigStep.fun_ontology.absurd (denoteP p))); eexists; split; [apply eval_val|intros u []].
  - destruct IHD1 as [e1 [f [He1 Hf]]]; destruct IHD2 as [e2 [a [He2 Ha]]].
    destruct (Hf a Ha) as [w [Hw Hwr]].
    exists (Fk e1 e2), w; split; [eapply eval_pair; eassumption|exact Hwr].
Qed.

(** Consistency survives atoms with content, and a realizer of an atom proves its judgement. *)
Theorem consistent_with_proof_atoms : ~ derivable Bot /\
  forall i v, realizesP (Atm i) v -> holdsJ (J i).
Proof.
  split.
  - intros D; destruct (derivation_realizesP Bot D) as [e [v [_ []]]].
  - intros i v H. exact (proj1 (combined_Pf_logically_sound v (J i) H)).
Qed.
End Interp.

Print Assumptions consistent_with_proof_atoms.
