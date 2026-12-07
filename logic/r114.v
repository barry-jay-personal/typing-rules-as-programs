(** * r114 (2026-12-04): the proof rules at ANY ontology declaring proof_ontology4's entries.
    declares_PO4 O: O declares the family Pf4, the seven generator rows and the allT4 row,
    exactly as proof_ontology4 does.  proof_rules: one theorem, a conjunction of the type
    theorems, refusals and examples of r111-r113, at every such O. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From BigStep Require identifiers lists department.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Meta Require m19.
From Reflect Require r85 r89 r91 r99 r100 r102.
From Reflect Require Import r1 r92 r97 r98 r101 r103 r104 r108 r109 r110 r111 r112 r113.
Open Scope string_scope.

Local Opaque qP dqP get_l get_r get_s equal get_par chkSF4 chkHF extQ4_1 subQF.

(** ** What an ontology must declare *)
Definition declares_PO4 (O : Combination) : Prop :=
  declares_Pf4 O /\
  O @ sym4_nm @r tp O ==> Sm D_sym4 /\ O @ tr4_nm @r tp O ==> Sm D_tr4 /\
  O @ pre4_nm @r tp O ==> Sm D_pre4 /\ O @ indN4_nm @r tp O ==> Sm D_indN4 /\
  O @ bc4_nm @r tp O ==> Sm D_bc4 /\
  O @ andI4_nm @r tp O ==> Sm D_andI4 /\ O @ mp4_nm @r tp O ==> Sm D_mp4 /\
  O @ allT4_nm @r tp O ==> Sm D_allT4.

Theorem proof_ontology4_declares : declares_PO4 proof_ontology4.
Proof.
  exact (conj (proj2 proof_ontology4_instance) (conj PO4_sym (conj PO4_tr (conj PO4_pre (conj PO4_indN
    (conj PO4_bc (conj PO4_andI (conj PO4_mp PO4_allT4)))))))).
Qed.

(** ** Lemmas at any O *)
Lemma allT4_type_any : forall O, O @ allT4_nm @r tp O ==> Sm D_allT4 -> forall f g,
  tp O @ 'label[allT4_nm] @r (r85.cN '* (qT f '* qT g)) ==> Sm (identifiers.code (Pf4 (EqJ sN f g))).
Proof.
  intros O Hr f g. eapply tp_abs; [exact Hr|]. apply elim_of_fwd.
  pose proof (allT4_elim_ok allT4_nm (tp O) (r85.cN '* (qT f '* qT g))) as E0.
  rewrite allE4_at in E0. destruct (combination_eq_dec r85.cN r85.cN) as [_|n]; [exact E0|contradiction].
Qed.

Lemma mp4_typed_any : forall O, O @ mp4_nm @r tp O ==> Sm D_mp4 -> infer O @ mp4_prf ==> Sm ('label[mp4_nm]).
Proof.
  intros O Hr. unfold mp4_prf.
  apply (infer_tag O (Ct2 tm_mp) mp4_nm (Ct2 tm_mp) D_mp4);
    [apply concrete_is_self_typed, Ct2_concrete|exact Hr|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec (Ct2 tm_mp) (Ct2 tm_mp)) as G.
  destruct (combination_eq_dec (Ct2 tm_mp) (Ct2 tm_mp)); [exact G|contradiction].
Qed.

(** The mp result p_Q1 is typed at any O declaring Pf4: the filled template (r111's tmpl_result). *)
Lemma p_Q1_typed_any : forall O, declares_Pf4 O -> infer O @ p_Q1 ==> Sm (Pf4 (ThmJ sB Q1)).
Proof.
  intros O HP. pose proof (fun r => proj2 (HP r (D_Pf4 r)) eq_refl) as HA.
  set (Xs := Fk (qT cP1) (Fk (qT cP2) Lf)).
  assert (S1 : exists a b c, qT cP1 = Fk (Fk a b) c)
    by (apply chkS4_fork_cert; rewrite dqT_qT, cP1_check4; reflexivity).
  assert (S2 : exists a b c, qT cP2 = Fk (Fk a b) c)
    by (apply chkS4_fork_cert; rewrite dqT_qT, cP2_check4; reflexivity).
  unfold p_Q1, pf4_name.
  apply (tmpl_result O HA Xs Xs (L2 (ThmJ sB P1) (ThmJ sB r108.P2)) (ThmJ sB Q1)).
  - intros i. unfold Xs. destruct (nthP_two i (qT cP1) (qT cP2)) as [->|[->| ->]];
      [apply concrete_is_self_typed, qT_concrete|apply concrete_is_self_typed, qT_concrete|apply infer_leaf].
  - intros i. unfold Xs. destruct (nthP_two i (qT cP1) (qT cP2)) as [->|[->| ->]]; [right|right|left]; auto.
  - intros i. unfold Xs. destruct i as [|[|j|]|];
      cbn [nthP BigStep.functions.left_of BigStep.functions.right_of];
      [rewrite dqT_qT; exact cP1_check4|rewrite dqT_qT; exact cP2_check4|rewrite !nthP_Lf; reflexivity
      |reflexivity|reflexivity].
  - unfold r108.P2. apply T_mp. reflexivity.
  - reflexivity.
Qed.

(** ** The proof rules, at any ontology that declares them *)
Theorem proof_rules : forall O, declares_PO4 O ->
  (** C1: allT4 builds the code of Pf4[EqJ N f g] from quoted f and g *)
  (forall f g, tp O @ 'label[allT4_nm] @r (r85.cN '* (qT f '* qT g)) ==> Sm (identifiers.code (Pf4 (EqJ sN f g)))) /\
  (** C2: sym *)
  (forall s f g, validS s = true ->
     tp O @ 'label[sym4_nm] @r Pf4 (EqJ s f g) ==> Sm (Pf4 (EqJ s g f))) /\
  (** C3: trans, and its refusal when the middles differ *)
  ((forall s f g h, validS s = true ->
     tp O @ 'label[tr4_nm] @r (Pf4 (EqJ s f g) '* Pf4 (EqJ s g h)) ==> Sm (Pf4 (EqJ s f h))) /\
   (forall s f g s2 g2 h, EqJ s2 g2 h <> EqJ s g h ->
     tp O @ 'label[tr4_nm] @r (Pf4 (EqJ s f g) '* Pf4 (EqJ s2 g2 h)) ==> Lf)) /\
  (** C4: instance (pre-composition with a total map), and its refusal when the sorts differ *)
  ((forall s f g s' M, validS s' = true ->
     tp O @ 'label[pre4_nm] @r (Pf4 (EqJ s f g) '* Pf4 (TotJ s' M s)) ==> Sm (Pf4 (EqJ s' (comp f M) (comp g M)))) /\
   (forall s f g s' M s2, s2 <> s ->
     tp O @ 'label[pre4_nm] @r (Pf4 (EqJ s f g) '* Pf4 (TotJ s' M s2)) ==> Lf)) /\
  (** C5: induction on N, boolean case *)
  ((forall p f b h, validS p = true ->
     tp O @ 'label[indN4_nm] @r (Pf4 (EqJ p (comp f (at0 zero)) b) '* Pf4 (EqJ (Fk sN p) (comp f stepNm) (comp h (withI f))))
       ==> Sm (Pf4 (EqJ (Fk sN p) f (recN b h)))) /\
   (forall p f G H, validS p = true ->
     tp O @ 'label[bc4_nm] @r (Pf4 (EqJ p (comp f (at0 tt)) G) '* Pf4 (EqJ p (comp f (at0 ff)) H))
       ==> Sm (Pf4 (EqJ (Fk sB p) f (bcase G H))))) /\
  (** C6: modus ponens and conjunction, and their refusals *)
  ((forall s p q, validS s = true ->
     tp O @ 'label[mp4_nm] @r (Pf4 (ThmJ s p) '* Pf4 (ThmJ s (impP p q))) ==> Sm (Pf4 (ThmJ s q))) /\
   (forall s p q, validS s = true ->
     tp O @ 'label[andI4_nm] @r (Pf4 (ThmJ s p) '* Pf4 (ThmJ s q)) ==> Sm (Pf4 (ThmJ s (andP p q)))) /\
   (forall s p s' p' q, (s', p') <> (s, p) ->
     tp O @ 'label[mp4_nm] @r (Pf4 (ThmJ s p) '* Pf4 (ThmJ s' (impP p' q))) ==> Lf) /\
   (forall s p s' q, s' <> s ->
     tp O @ 'label[andI4_nm] @r (Pf4 (ThmJ s p) '* Pf4 (ThmJ s' q)) ==> Lf)) /\
  (** C7: examples: two tagged certificates, and mp applied to P1 and P1 => Q1 *)
  ((infer O @ 'tagged['K1 (qT (r99.crt r100.pf_notnot)), pf4_name (EqJ sB (comp r100.notB r100.notB) 'I)]
      ==> Sm (Pf4 (EqJ sB (comp r100.notB r100.notB) 'I)) /\
    infer O @ p_x0 ==> Sm (Pf4 (EqJ sN 'I r102.plus0N))) /\
   (infer_expression O @ (mp4_prf @ (p_P1 '* p_P2)) ==> Sm (Pf4 (ThmJ sB Q1)) /\
    mp4_prf @ (p_P1 '* p_P2) ==> p_Q1 /\ infer O @ p_Q1 ==> Sm (Pf4 (ThmJ sB Q1)))) /\
  (** C8: empty types: no proof of the proposition I at B, none of x + 0 = succ x *)
  ((forall v, ~ infer O @ v ==> Sm (Pf4 (ThmJ sB 'I))) /\
   (forall v, ~ infer O @ v ==> Sm (Pf4 (EqJ sN r102.plus0N m19.sucp)))).
Proof.
  intros O (HP & Hs & Ht & Hp & Hn & Hb & Ha & Hm & Hall).
  refine (conj (allT4_type_any O Hall) (conj (sym4_type O Hs)
    (conj (conj (tr4_type O Ht) (trans4_mismatch O Ht)) (conj (conj (pre4_type O Hp) (instance4_refusal O Hp))
    (conj (conj (indN4_type O Hn) (bc4_type O Hb))
    (conj (conj (mp4_type O Hm) (conj (andI4_type O Ha) (conj (mp4_refusal O Hm) (andI4_refusal O Ha))))
    (conj _ _))))))).
  - (* C7 *)
    split; [split|].
    + apply (Pf4_intro_any O HP); [exact notnot_check4|reflexivity].
    + apply (Pf4_intro_any O HP); [exact cert_x0_check4|reflexivity].
    + assert (H1 : infer O @ p_P1 ==> Sm (Pf4 (ThmJ sB P1)))
        by (apply (Pf4_intro_any O HP); [exact cP1_check4|reflexivity]).
      assert (H2 : infer O @ p_P2 ==> Sm (Pf4 (ThmJ sB r108.P2)))
        by (apply (Pf4_intro_any O HP); [exact cP2_check4|reflexivity]).
      split; [|split; [exact mp_eval_PO4|exact (p_Q1_typed_any O HP)]].
      eapply ie_fork; [apply ie_stem, (mp4_typed_any O Hm)|apply ie_stem, pair_typed; [exact H1|exact H2]|].
      exact (mp4_type O Hm sB P1 Q1 eq_refl).
  - (* C8 *)
    split.
    + intros v H. destruct (Thm4_sound O HP v sB 'I H) as [_ K].
      pose proof (K ff vals_ff) as Hf. apply I_iff in Hf.
      assert (D : ceq tt ff = false) by (vm_compute; reflexivity). rewrite Hf in D.
      rewrite (proj2 (ceq_iff ff ff) eq_refl) in D. discriminate.
    + intros v H. apply (Pf4_logically_sound O HP) in H as [H _]. cbn [holdsJ] in H.
      pose proof (agreeS_trans _ _ _ _ r102.x_eq_x_plus_0 H) as K. apply agreeS_N_agree in K.
      assert (Hz : 'I @ zero ==> zero) by (apply I_iff; reflexivity).
      pose proof (proj1 (K 0 zero) Hz) as Hs'. cbn [department.numeral] in Hs'.
      pose proof (eval_deterministic _ _ Hs' _ (m19.sucp_eval zero)) as E. unfold succ, zero in E. discriminate.
Qed.

Corollary proof_rules_PO4 : ltac:(let T := type of (proof_rules proof_ontology4 proof_ontology4_declares) in exact T).
Proof. exact (proof_rules proof_ontology4 proof_ontology4_declares). Qed.

Print Assumptions proof_rules.
