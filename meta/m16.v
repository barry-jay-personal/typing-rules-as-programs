(** * Meta-theory: one rule for application, by the type application ##
    (2026-12-01).  T ## e => R: the type T applied to the frozen expression e
    gives R.  Expression typing and ## are defined together. *)
From Stdlib Require Import String List Bool Arith Lia.
From BigStep Require Import tree typing soundness paper_ontology booleans functions identifiers.
From Meta Require Import m13 m14 m15.
Local Notation PO := paper_ontology.

Inductive Ed : Combination -> Ty -> Prop :=
| Ed_val : forall v T, Vc v T -> Ed (Sm v) T
| Ed_app : forall e1 e2 T R, Ed e1 T -> TApp T e2 R -> Ed (Fk e1 e2) R
| Ed_conv : forall e e1 e2 t, Ed e (TFrz e1) -> e1 ==> t -> e2 ==> t -> Ed e (TFrz e2)
with TApp : Ty -> Combination -> Ty -> Prop :=
| TApp_pi : forall A F e, Ed e A -> respects F -> TApp (TPi A F) e (F e)
| TApp_all : forall F e, respects F -> TApp (TAll F) e (F e)
| TApp_base : forall F U R e, Ed e (base U) -> tp PO @ F @r U ==> Sm R -> TApp (base F) e (base R).

Scheme Ed_ind2 := Induction for Ed Sort Prop
with TApp_ind2 := Induction for TApp Sort Prop.

Theorem Ec_iff_Ed : forall e T, Ec e T <-> Ed e T.
Proof.
  intros e T; split; intros H.
  - induction H.
    + apply Ed_val, H.
    + eapply Ed_app; [exact IHEc1|apply TApp_pi; assumption].
    + eapply Ed_app; [exact IHEc|apply TApp_all; assumption].
    + eapply Ed_app; [exact IHEc1|eapply TApp_base; eassumption].
    + eapply Ed_conv; eassumption.
  - induction H using Ed_ind2 with
      (P0 := fun T e R _ => forall e1, Ec e1 T -> Ec (Fk e1 e) R).
    + apply Ec_val, v0.
    + apply IHEd0, IHEd.
    + eapply Ec_conv; eassumption.
    + intros e1 H1. eapply Ec_app; eassumption.
    + intros e1 H1. eapply Ec_app_all; eassumption.
    + intros e1 H1. eapply Ec_app_base; eassumption.
Qed.

Theorem Ed_sound : forall e T, Ed e T -> hasP e T.
Proof. intros e T H; apply Ec_sound, Ec_iff_Ed, H. Qed.
Print Assumptions Ed_sound.
