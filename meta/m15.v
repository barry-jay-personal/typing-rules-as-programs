(** * Meta-theory: consolidated rules (2026-12-01).  Seven rules, equivalent
    to the full rules of m13. *)
From Stdlib Require Import String List Bool Arith Lia.
From BigStep Require Import tree typing soundness paper_ontology booleans functions identifiers.
From Meta Require Import m13 m14.
Local Notation PO := paper_ontology.

Inductive Vc : Combination -> Ty -> Prop :=
| Vc_frozen : forall v e t, e ==> t -> infer PO @ v ==> Sm t -> Vc v (TFrz e)
| Vc_pi : forall v A F, (forall a, has a A -> forall w, v @ a ==> w -> Vc w (F (Sm a))) -> Vc v (TPi A F)
| Vc_all : forall v F, (forall a w, v @ a ==> w -> Vc w (F (Sm a))) -> Vc v (TAll F).

Inductive Ec : Combination -> Ty -> Prop :=
| Ec_val : forall v T, Vc v T -> Ec (Sm v) T
| Ec_app : forall e1 e2 A F, Ec e1 (TPi A F) -> Ec e2 A -> respects F -> Ec (Fk e1 e2) (F e2)
| Ec_app_all : forall e1 e2 F, Ec e1 (TAll F) -> respects F -> Ec (Fk e1 e2) (F e2)
| Ec_app_base : forall e1 e2 F U R, Ec e1 (base F) -> Ec e2 (base U) -> tp PO @ F @r U ==> Sm R ->
    Ec (Fk e1 e2) (base R)
| Ec_conv : forall e e1 e2 t, Ec e (TFrz e1) -> e1 ==> t -> e2 ==> t -> Ec e (TFrz e2).

(** ** Equivalence with the full rules *)
Fixpoint V_Vc (v : Combination) (T : Ty) (H : V v T) {struct H} : Vc v T.
Proof.
  destruct H as [|u U H1|u1 u2 U1 U2 Ht H1 H2 HL|f n F D H1 HD HG|v A F Hall|v F Hall|v e t He H1].
  - apply (Vc_frozen _ _ Lf (eval_val _)), infer_leaf.
  - apply (Vc_frozen _ _ (Sm U) (eval_val _)), (proj1 (has_base _ _)), (V_sound _ _ (V_stem _ _ H1)).
  - apply (Vc_frozen _ _ (Fk U1 U2) (eval_val _)), (proj1 (has_base _ _)), (V_sound _ _ (V_fork _ _ _ _ Ht H1 H2 HL)).
  - apply (Vc_frozen _ _ ('label[n]) (eval_val _)), (proj1 (has_base _ _)), (V_sound _ _ (V_tag _ _ _ _ H1 HD HG)).
  - apply Vc_pi; intros a Ha w Hw. exact (V_Vc _ _ (Hall a Ha w Hw)).
  - apply Vc_all; intros a w Hw. exact (V_Vc _ _ (Hall a w Hw)).
  - apply (Vc_frozen _ _ t He), (proj1 (has_base _ _)), (V_sound _ _ H1).
Defined.

Fixpoint Vc_V (v : Combination) (T : Ty) (H : Vc v T) {struct H} : V v T.
Proof.
  destruct H as [v e t He Hv|v A F Hall|v F Hall].
  - eapply V_lock; [exact He|apply V_base, Hv].
  - apply V_pi; intros a Ha w Hw. exact (Vc_V _ _ (Hall a Ha w Hw)).
  - apply V_all; intros a w Hw. exact (Vc_V _ _ (Hall a w Hw)).
Defined.

Theorem V_iff_Vc : forall v T, V v T <-> Vc v T.
Proof. intros v T; split; [apply V_Vc|apply Vc_V]. Qed.

Theorem E_iff_Ec : forall e T, E e T <-> Ec e T.
Proof.
  intros e T; split; intros H; induction H.
  - apply Ec_val, V_Vc, H.
  - eapply Ec_app; eassumption.
  - eapply Ec_app_all; eassumption.
  - eapply Ec_app_base; eassumption.
  - eapply Ec_conv; [|apply eval_val|exact H0]. exact IHE.
  - eapply Ec_conv; [exact IHE|exact H0|apply eval_val].
  - apply E_val, Vc_V, H.
  - eapply E_app; eassumption.
  - eapply E_app_all; eassumption.
  - eapply E_app_base; eassumption.
  - eapply E_lock; [eapply E_unlock; [exact IHEc|exact H0]|exact H1].
Qed.

(** So the consolidated rules are sound, by the soundness of the full rules. *)
Theorem Ec_sound : forall e T, Ec e T -> hasP e T.
Proof. intros e T H; apply E_sound, E_iff_Ec, H. Qed.
Print Assumptions Ec_sound.
