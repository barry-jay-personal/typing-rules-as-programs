(** * r124 (2026-12-05): the examples and refusals at proof_ontology6, flat (DESIGN_FLAT stage 6).
    r113's *_PO4 examples and refusals and r118's rule examples, restated at PO6:
    proofs are tagged[sg c, Fk pf_nm J] (c the raw certificate, filled raw by sub);
    allTF returns the singleton sg (Pf J), typed Sg (Pf J), and sg_read reads Pf J back. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require r85 r89 r91 r99 r100 r102 r113 r118.
From Reflect Require Import r1 r92 r97 r98 r101 r103 r104 r108 r109 r110 r111 r115 r116 r119 r120 r121 r122 r123.
Open Scope string_scope.

Local Notation PO6 := proof_ontology6.
Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged.

Definition HP6 : declares_Pf PO6 := proj1 PO6_Pf_Sg.
Definition HS6 : declares_Sg PO6 := proj2 PO6_Pf_Sg.
Lemma PO6_symF : PO6 @ symF_nm @r tp PO6 ==> Sm D_symF. Proof. apply PO6_row; reflexivity. Qed.
Lemma PO6_trF : PO6 @ trF_nm @r tp PO6 ==> Sm D_trF. Proof. apply PO6_row; reflexivity. Qed.
Lemma PO6_preF : PO6 @ preF_nm @r tp PO6 ==> Sm D_preF. Proof. apply PO6_row; reflexivity. Qed.
Lemma PO6_andIF : PO6 @ andIF_nm @r tp PO6 ==> Sm D_andIF. Proof. apply PO6_row; reflexivity. Qed.
Lemma PO6_mpF : PO6 @ mpF_nm @r tp PO6 ==> Sm D_mpF. Proof. apply PO6_row; reflexivity. Qed.
Lemma PO6_allTF : PO6 @ allTF_nm @r tp PO6 ==> Sm D_allTF. Proof. apply PO6_row; reflexivity. Qed.
Lemma PO6_r0 : PO6 @ rule0F_nm @r tp PO6 ==> Sm D_rule0F. Proof. apply PO6_row; reflexivity. Qed.
Lemma PO6_r1 : PO6 @ rule1F_nm @r tp PO6 ==> Sm D_rule1F. Proof. apply PO6_row; reflexivity. Qed.
Lemma PO6_r2 : PO6 @ rule2F_nm @r tp PO6 ==> Sm D_rule2F. Proof. apply PO6_row; reflexivity. Qed.

(** ** Generators as values *)
Definition symF_prf : Combination := 'tagged[CtF1 tm_sym, symF_nm].
Definition preF_prf : Combination := 'tagged[CtF2 tm_pre, preF_nm].
Definition andIF_prf : Combination := 'tagged[CtF2 tm_andI, andIF_nm].
Lemma symF_typed : infer PO6 @ symF_prf ==> Sm ('label[symF_nm]). Proof. exact (genF1_typed PO6 HS6 _ _ PO6_symF). Qed.
Lemma preF_typed : infer PO6 @ preF_prf ==> Sm ('label[preF_nm]). Proof. exact (genF2_typed PO6 HS6 _ _ PO6_preF). Qed.
Lemma andIF_typed : infer PO6 @ andIF_prf ==> Sm ('label[andIF_nm]). Proof. exact (genF2_typed PO6 HS6 _ _ PO6_andIF). Qed.
Lemma mpF_typed : infer PO6 @ mpF_prf ==> Sm ('label[mpF_nm]). Proof. exact (genF2_typed PO6 HS6 _ _ PO6_mpF). Qed.

Lemma gen1F_eval : forall tm nm c J, 'tagged[CtF1 tm, nm] @ 'tagged[sg c, Fk pf_nm J]
  ==> 'tagged[sg (sub (Fk c Lf) (extT4 tm (L1 J))), Fk pf_nm (chkH (L1 J) (extT4 tm (L1 J)))].
Proof. intros. apply tagged_eval, CtF_eval, gF1_eval. Qed.
Lemma gen2F_eval : forall tm nm c1 J1 c2 J2, 'tagged[CtF2 tm, nm] @ ('tagged[sg c1, Fk pf_nm J1] '* 'tagged[sg c2, Fk pf_nm J2])
  ==> 'tagged[sg (sub (Fk c1 (Fk c2 Lf)) (extT4 tm (L2 J1 J2))), Fk pf_nm (chkH (L2 J1 J2) (extT4 tm (L2 J1 J2)))].
Proof. intros. apply tagged_eval, CtF_eval, gF2_eval. Qed.

(** ** x = x + 0 *)
Theorem x_eq_x_plus_0_PO6 : infer PO6 @ p_x0 ==> Sm (Pf (EqJ sN 'I r102.plus0N)).
Proof. apply (Pf_intro_O PO6 HP6 HS6); [exact cert_x0_check4|reflexivity]. Qed.

(** ** The instance at 1, through the instance generator *)
Definition p_one6 : Combination := 'tagged[sg r113.c_one, Fk pf_nm (TotJ sU r100.one_map sN)].
Lemma p_one6_typed : infer PO6 @ p_one6 ==> Sm (Pf (TotJ sU r100.one_map sN)).
Proof. apply (Pf_intro_O PO6 HP6 HS6); [exact r113.c_one_check4|reflexivity]. Qed.

Definition p_x0_at1F : Combination :=
  'tagged[sg (sub (Fk r102.cert_x0' (Fk r113.c_one Lf))
                (extT4 tm_pre (L2 (EqJ sN 'I r102.plus0N) (TotJ sU r100.one_map sN)))),
          Fk pf_nm (EqJ sU (comp 'I r100.one_map) (comp r102.plus0N r100.one_map))].
Lemma pre_x0_evalF : preF_prf @ (p_x0 '* p_one6) ==> p_x0_at1F.
Proof.
  pose proof (gen2F_eval tm_pre preF_nm r102.cert_x0' (EqJ sN 'I r102.plus0N) r113.c_one (TotJ sU r100.one_map sN)) as E.
  rewrite T_pre in E by reflexivity. exact E.
Qed.
Theorem one_eq_one_plus_0_PO6 : preF_prf @ (p_x0 '* p_one6) ==> p_x0_at1F /\
  infer PO6 @ p_x0_at1F ==> Sm (Pf (EqJ sU (comp 'I r100.one_map) (comp r102.plus0N r100.one_map))).
Proof.
  split; [exact pre_x0_evalF|].
  eapply (tp_sound PO6 proof_ontology6_sound);
    [apply preF_typed|apply pair_typed; [exact x_eq_x_plus_0_PO6|exact p_one6_typed]
    |apply (preF_type PO6 PO6_preF sN 'I r102.plus0N sU r100.one_map); reflexivity|exact pre_x0_evalF].
Qed.

(** ** sym on x = x + 0 *)
Definition p_x0_symF : Combination :=
  'tagged[sg (sub (Fk r102.cert_x0' Lf) (extT4 tm_sym (L1 (EqJ sN 'I r102.plus0N)))), Fk pf_nm (EqJ sN r102.plus0N 'I)].
Lemma sym_x0_evalF : symF_prf @ p_x0 ==> p_x0_symF.
Proof.
  pose proof (gen1F_eval tm_sym symF_nm r102.cert_x0' (EqJ sN 'I r102.plus0N)) as E.
  rewrite T_sym in E by reflexivity. exact E.
Qed.
Theorem sym_example_PO6 : symF_prf @ p_x0 ==> p_x0_symF /\ infer PO6 @ p_x0_symF ==> Sm (Pf (EqJ sN r102.plus0N 'I)).
Proof.
  split; [exact sym_x0_evalF|].
  eapply (tp_sound PO6 proof_ontology6_sound);
    [apply symF_typed|exact x_eq_x_plus_0_PO6|apply (symF_type PO6 PO6_symF sN 'I r102.plus0N); reflexivity
    |exact sym_x0_evalF].
Qed.

(** ** not (not b) = b *)
Theorem not_not_PO6 : infer PO6 @ 'tagged[sg (r99.crt r100.pf_notnot), Fk pf_nm (EqJ sB (comp r100.notB r100.notB) 'I)]
  ==> Sm (Pf (EqJ sB (comp r100.notB r100.notB) 'I)).
Proof. apply (Pf_intro_O PO6 HP6 HS6); [exact notnot_check4|reflexivity]. Qed.

(** ** allTF builds the singleton of Pf (EqJ N I plus0N); sg_read reads the type back,
    and a certificate inhabits it *)
Definition arg0F : Combination := r85.cN '* (sg 'I '* sg r102.plus0N).
Theorem allT_example_PO6 : exists w P,
  allTF @ arg0F ==> w /\ infer PO6 @ w ==> Sm (Sg P) /\ sg_read @ w ==> P /\ infer PO6 @ p_x0 ==> Sm P.
Proof.
  exists (sg (Pf (EqJ sN 'I r102.plus0N))), (Pf (EqJ sN 'I r102.plus0N)).
  split; [apply allTF_eval|]. split.
  - eapply (tp_sound PO6 proof_ontology6_sound);
      [exact (allTF_typed PO6 PO6_allTF HS6)
      |apply pair_typed; [apply concrete_is_self_typed, r85.cN_concrete
                         |apply pair_typed; apply (sg_typed_one PO6 HS6)]
      |apply (allTF_type PO6 PO6_allTF)
      |apply allTF_eval].
  - split; [apply allTF_read|exact x_eq_x_plus_0_PO6].
Qed.

(** ** Modus ponens on typed theorems *)
Lemma p_P1F_typed : infer PO6 @ p_P1F ==> Sm (Pf (ThmJ sB P1)).
Proof. apply (Pf_intro_O PO6 HP6 HS6); [exact cP1_check4|reflexivity]. Qed.
Lemma p_P2F_typed : infer PO6 @ p_P2F ==> Sm (Pf (ThmJ sB r108.P2)).
Proof. apply (Pf_intro_O PO6 HP6 HS6); [exact cP2_check4|reflexivity]. Qed.
Lemma mpF_P1P2_type : tp PO6 @ 'label[mpF_nm] @r (Pf (ThmJ sB P1) '* Pf (ThmJ sB r108.P2)) ==> Sm (Pf (ThmJ sB Q1)).
Proof. exact (mpF_type PO6 PO6_mpF sB P1 Q1 eq_refl). Qed.
Theorem mp_example_PO6 : infer_expression PO6 @ (mpF_prf @ (p_P1F '* p_P2F)) ==> Sm (Pf (ThmJ sB Q1)) /\
  mpF_prf @ (p_P1F '* p_P2F) ==> p_Q1F /\ infer PO6 @ p_Q1F ==> Sm (Pf (ThmJ sB Q1)).
Proof.
  split; [|split; [exact mpF_eval|]].
  - eapply ie_fork; [apply ie_stem, mpF_typed|apply ie_stem, pair_typed; [exact p_P1F_typed|exact p_P2F_typed]
      |exact mpF_P1P2_type].
  - eapply (tp_sound PO6 proof_ontology6_sound);
      [apply mpF_typed|apply pair_typed; [exact p_P1F_typed|exact p_P2F_typed]|exact mpF_P1P2_type|exact mpF_eval].
Qed.
Corollary Q1_true_PO6 : forall a, vals sB a -> Q1 @ a ==> tt.
Proof. destruct (Thm_sound PO6 HP6 p_Q1F sB Q1 (proj2 (proj2 mp_example_PO6))) as [_ K]. exact K. Qed.

(** ** Conjunction: P1 and (the mp result) Q1 *)
Definition p_andQF : Combination :=
  'tagged[sg (sub (Fk cP1 (Fk (sub (Fk cP1 (Fk cP2 Lf)) (extT4 tm_mp (L2 (ThmJ sB P1) (ThmJ sB r108.P2)))) Lf))
                (extT4 tm_andI (L2 (ThmJ sB P1) (ThmJ sB Q1)))),
          Fk pf_nm (ThmJ sB (andP P1 Q1))].
Lemma andI_evalF : andIF_prf @ (p_P1F '* p_Q1F) ==> p_andQF.
Proof.
  pose proof (gen2F_eval tm_andI andIF_nm cP1 (ThmJ sB P1)
    (sub (Fk cP1 (Fk cP2 Lf)) (extT4 tm_mp (L2 (ThmJ sB P1) (ThmJ sB r108.P2)))) (ThmJ sB Q1)) as E.
  rewrite T_andI in E by reflexivity. exact E.
Qed.
Lemma andIF_P1Q1_type : tp PO6 @ 'label[andIF_nm] @r (Pf (ThmJ sB P1) '* Pf (ThmJ sB Q1)) ==> Sm (Pf (ThmJ sB (andP P1 Q1))).
Proof. exact (andIF_type PO6 PO6_andIF sB P1 Q1 eq_refl). Qed.
Theorem andI_example_PO6 : infer_expression PO6 @ (andIF_prf @ (p_P1F '* p_Q1F)) ==> Sm (Pf (ThmJ sB (andP P1 Q1))) /\
  andIF_prf @ (p_P1F '* p_Q1F) ==> p_andQF /\ infer PO6 @ p_andQF ==> Sm (Pf (ThmJ sB (andP P1 Q1))).
Proof.
  pose proof (proj2 (proj2 mp_example_PO6)) as HQ.
  split; [|split; [exact andI_evalF|]].
  - eapply ie_fork; [apply ie_stem, andIF_typed|apply ie_stem, pair_typed; [exact p_P1F_typed|exact HQ]
      |exact andIF_P1Q1_type].
  - eapply (tp_sound PO6 proof_ontology6_sound);
      [apply andIF_typed|apply pair_typed; [exact p_P1F_typed|exact HQ]|exact andIF_P1Q1_type|exact andI_evalF].
Qed.

(** ** Refusals *)
Theorem trans_x0_x0_refused_PO6 :
  tp PO6 @ 'label[trF_nm] @r (Pf (EqJ sN 'I r102.plus0N) '* Pf (EqJ sN 'I r102.plus0N)) ==> Lf.
Proof.
  apply (transF_mismatch PO6 PO6_trF sN 'I r102.plus0N sN 'I r102.plus0N).
  intro E. vm_compute in E. discriminate E.
Qed.
Theorem instance_tt_refused_PO6 :
  tp PO6 @ 'label[preF_nm] @r (Pf (EqJ sN 'I r102.plus0N) '* Pf (TotJ sU ('K1 tt) sB)) ==> Lf.
Proof. apply (instanceF_refusal PO6 PO6_preF sN 'I r102.plus0N sU ('K1 tt) sB). discriminate. Qed.
Theorem mp_mismatch_refused_PO6 :
  tp PO6 @ 'label[mpF_nm] @r (Pf (ThmJ sB Q1) '* Pf (ThmJ sB r108.P2)) ==> Lf.
Proof.
  apply (mpF_refusal PO6 PO6_mpF sB Q1 sB P1 Q1). intro E. apply (f_equal snd) in E. cbn [snd] in E.
  assert (D : ceq P1 Q1 = false) by (vm_compute; reflexivity). rewrite E in D.
  rewrite (proj2 (ceq_iff Q1 Q1) eq_refl) in D. discriminate.
Qed.
Theorem andI_sorts_refused_PO6 :
  tp PO6 @ 'label[andIF_nm] @r (Pf (ThmJ sB P1) '* Pf (ThmJ sN T)) ==> Lf.
Proof. apply (andIF_refusal PO6 PO6_andIF sB P1 sN T). discriminate. Qed.
Theorem no_thm_I_PO6 : forall v, ~ infer PO6 @ v ==> Sm (Pf (ThmJ sB 'I)).
Proof.
  intros v H. destruct (Thm_sound PO6 HP6 v sB 'I H) as [_ K].
  pose proof (K ff vals_ff) as Hf. apply I_iff in Hf.
  assert (D : ceq tt ff = false) by (vm_compute; reflexivity). rewrite Hf in D.
  rewrite (proj2 (ceq_iff ff ff) eq_refl) in D. discriminate.
Qed.
Theorem plus0_succ_empty_PO6 : forall v, ~ infer PO6 @ v ==> Sm (Pf (EqJ sN r102.plus0N m19.sucp)).
Proof.
  intros v H. apply (Pf_logically_sound PO6 HP6) in H as [H _]. cbn [holdsJ] in H.
  pose proof (agreeS_trans _ _ _ _ r102.x_eq_x_plus_0 H) as K. apply agreeS_N_agree in K.
  assert (Hz : 'I @ zero ==> zero) by (apply I_iff; reflexivity).
  pose proof (proj1 (K 0 zero) Hz) as Hs. cbn [department.numeral] in Hs.
  pose proof (eval_deterministic _ _ Hs _ (m19.sucp_eval zero)) as E. unfold succ, zero in E. discriminate.
Qed.
Theorem allT_bool_refused_PO6 : tp PO6 @ 'label[allTF_nm] @r (Lf '* (Sg 'I '* Sg 'I)) ==> Lf.
Proof. apply (allTF_refuses PO6 PO6_allTF). intro E. unfold r85.cN in E. discriminate. Qed.

(** ** r118's rule examples, at PO6 *)
Definition p_reflF6 : Combination :=
  'tagged[sg (sub Lf (rnode (tg 0) (r99.tup [sN; r102.plus0N]) Lf Lf)), Fk pf_nm r118.J_refl].
Lemma reflF6_eval : rule0F_prf @ sg r118.X_refl ==> p_reflF6.
Proof.
  pose proof (rule0F_eval (tg 0) (r99.tup [sN; r102.plus0N])) as E.
  rewrite (chk_rnode_ok Lf _ _ Lf Lf Lf Lf r118.J_refl r118.rule_refl eq_refl eq_refl) in E. exact E.
Qed.
Theorem refl_example_PO6 : infer_expression PO6 @ (rule0F_prf @ sg r118.X_refl) ==> Sm (Pf r118.J_refl) /\
  rule0F_prf @ sg r118.X_refl ==> p_reflF6 /\ infer PO6 @ p_reflF6 ==> Sm (Pf r118.J_refl).
Proof.
  pose proof (rule0F_type PO6 PO6_r0 _ _ _ r118.rule_refl) as Ty.
  split; [|split; [exact reflF6_eval|]].
  - eapply ie_fork; [apply ie_stem, (rule0F_typed PO6 HS6 PO6_r0)|apply ie_stem, (sg_typed_one PO6 HS6)|exact Ty].
  - eapply (tp_sound PO6 proof_ontology6_sound);
      [apply (rule0F_typed PO6 HS6 PO6_r0)|apply (sg_typed_one PO6 HS6)|exact Ty|exact reflF6_eval].
Qed.

Definition p_congF6 : Combination :=
  'tagged[sg (sub (Fk r102.cert_x0' Lf) (rnode (tg 4) r118.P_cong (hole 0) Lf)), Fk pf_nm r118.J_cong].
Lemma congF6_eval : rule1F_prf @ (sg (Fk (tg 4) r118.P_cong) '* p_x0) ==> p_congF6.
Proof.
  pose proof (rule1F_eval (tg 4) r118.P_cong r102.cert_x0' J_x0) as E.
  rewrite (chk_rnode_ok (L1 J_x0) (tg 4) r118.P_cong (hole 0) Lf _ _ r118.J_cong r118.rule_cong (premOK_self _) eq_refl) in E.
  exact E.
Qed.
Theorem cong_example_PO6 :
  infer_expression PO6 @ (rule1F_prf @ (sg (Fk (tg 4) r118.P_cong) '* p_x0)) ==> Sm (Pf r118.J_cong) /\
  rule1F_prf @ (sg (Fk (tg 4) r118.P_cong) '* p_x0) ==> p_congF6 /\ infer PO6 @ p_congF6 ==> Sm (Pf r118.J_cong).
Proof.
  pose proof (rule1F_type PO6 PO6_r1 _ _ _ _ _ r118.rule_cong (premOK_self J_x0)) as Ty.
  assert (A : infer PO6 @ (sg (Fk (tg 4) r118.P_cong) '* p_x0) ==> Sm (Sg (Fk (tg 4) r118.P_cong) '* Pf J_x0))
    by (apply pair_typed; [apply (sg_typed_one PO6 HS6)|exact x_eq_x_plus_0_PO6]).
  split; [|split; [exact congF6_eval|]].
  - eapply ie_fork; [apply ie_stem, (rule1F_typed PO6 HS6 PO6_r1)|apply ie_stem, A|exact Ty].
  - eapply (tp_sound PO6 proof_ontology6_sound); [apply (rule1F_typed PO6 HS6 PO6_r1)|exact A|exact Ty|exact congF6_eval].
Qed.

Definition J_one6 : Combination := TotJ sU r100.one_map sN.
Definition p_fstF6 : Combination :=
  'tagged[sg (sub (Fk r113.c_one Lf) (rnode (tg 11) r118.P_fst (hole 0) Lf)), Fk pf_nm r118.J_fst].
Lemma fstF6_eval : rule1F_prf @ (sg (Fk (tg 11) r118.P_fst) '* p_one6) ==> p_fstF6.
Proof.
  pose proof (rule1F_eval (tg 11) r118.P_fst r113.c_one J_one6) as E.
  rewrite (chk_rnode_ok (L1 J_one6) (tg 11) r118.P_fst (hole 0) Lf _ _ r118.J_fst r118.rule_fst (premOK_self _) eq_refl) in E.
  exact E.
Qed.
Theorem law_example_PO6 :
  infer_expression PO6 @ (rule1F_prf @ (sg (Fk (tg 11) r118.P_fst) '* p_one6)) ==> Sm (Pf r118.J_fst) /\
  rule1F_prf @ (sg (Fk (tg 11) r118.P_fst) '* p_one6) ==> p_fstF6 /\ infer PO6 @ p_fstF6 ==> Sm (Pf r118.J_fst).
Proof.
  pose proof (rule1F_type PO6 PO6_r1 _ _ _ _ _ r118.rule_fst (premOK_self J_one6)) as Ty.
  assert (A : infer PO6 @ (sg (Fk (tg 11) r118.P_fst) '* p_one6) ==> Sm (Sg (Fk (tg 11) r118.P_fst) '* Pf J_one6))
    by (apply pair_typed; [apply (sg_typed_one PO6 HS6)|exact p_one6_typed]).
  split; [|split; [exact fstF6_eval|]].
  - eapply ie_fork; [apply ie_stem, (rule1F_typed PO6 HS6 PO6_r1)|apply ie_stem, A|exact Ty].
  - eapply (tp_sound PO6 proof_ontology6_sound); [apply (rule1F_typed PO6 HS6 PO6_r1)|exact A|exact Ty|exact fstF6_eval].
Qed.

Definition p_tprF6 : Combination :=
  'tagged[sg (sub (Fk r113.c_one (Fk r113.c_one Lf)) (rnode (tg 26) r118.P_tpr (hole 0) (hole 1))), Fk pf_nm r118.J_tpr].
Lemma tprF6_eval : rule2F_prf @ (sg (Fk (tg 26) r118.P_tpr) '* (p_one6 '* p_one6)) ==> p_tprF6.
Proof.
  pose proof (rule2F_eval (tg 26) r118.P_tpr r113.c_one J_one6 r113.c_one J_one6) as E.
  rewrite (chk_rnode_ok (L2 J_one6 J_one6) (tg 26) r118.P_tpr (hole 0) (hole 1) _ _ r118.J_tpr r118.rule_tpr
    (premOK_self _) (premOK_self _)) in E.
  exact E.
Qed.
Theorem tpr_example_PO6 :
  infer_expression PO6 @ (rule2F_prf @ (sg (Fk (tg 26) r118.P_tpr) '* (p_one6 '* p_one6))) ==> Sm (Pf r118.J_tpr) /\
  rule2F_prf @ (sg (Fk (tg 26) r118.P_tpr) '* (p_one6 '* p_one6)) ==> p_tprF6 /\
  infer PO6 @ p_tprF6 ==> Sm (Pf r118.J_tpr).
Proof.
  pose proof (rule2F_type PO6 PO6_r2 _ _ _ _ _ _ _ r118.rule_tpr (premOK_self J_one6) (premOK_self J_one6)) as Ty.
  assert (A : infer PO6 @ (sg (Fk (tg 26) r118.P_tpr) '* (p_one6 '* p_one6))
    ==> Sm (Sg (Fk (tg 26) r118.P_tpr) '* (Pf J_one6 '* Pf J_one6)))
    by (apply pair_typed; [apply (sg_typed_one PO6 HS6)|apply pair_typed; exact p_one6_typed]).
  split; [|split; [exact tprF6_eval|]].
  - eapply ie_fork; [apply ie_stem, (rule2F_typed PO6 HS6 PO6_r2)|apply ie_stem, A|exact Ty].
  - eapply (tp_sound PO6 proof_ontology6_sound); [apply (rule2F_typed PO6 HS6 PO6_r2)|exact A|exact Ty|exact tprF6_eval].
Qed.

Theorem rule0_sym_refused_PO6 : tp PO6 @ 'label[rule0F_nm] @r Sg (Fk (tg 1) (r99.tup [sN; 'I; r102.plus0N])) ==> Lf.
Proof. apply (rule0F_refuses PO6 PO6_r0). vm_compute. reflexivity. Qed.
Theorem rule2_trans_refused_PO6 : tp PO6 @ 'label[rule2F_nm] @r
  (Sg (Fk (tg 2) (r99.tup [sN; 'I; r102.plus0N; r102.plus0N])) '* (Pf J_x0 '* Pf J_x0)) ==> Lf.
Proof. apply (rule2F_refuses PO6 PO6_r2). vm_compute. reflexivity. Qed.

Definition r124_results := (x_eq_x_plus_0_PO6, one_eq_one_plus_0_PO6, sym_example_PO6, not_not_PO6,
  allT_example_PO6, mp_example_PO6, Q1_true_PO6, andI_example_PO6,
  (trans_x0_x0_refused_PO6, instance_tt_refused_PO6, mp_mismatch_refused_PO6, andI_sorts_refused_PO6,
   no_thm_I_PO6, plus0_succ_empty_PO6, allT_bool_refused_PO6),
  (refl_example_PO6, cong_example_PO6, law_example_PO6, tpr_example_PO6, rule0_sym_refused_PO6,
   rule2_trans_refused_PO6)).
Print Assumptions r124_results.
