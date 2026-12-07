(** * r113 (2026-12-04): proof_ontology4, stage E: the examples.
    Theorems are values of Pf4[ThmJ s p]; andI and mp are generators on Pf4.
    x = x + 0; its instance at 1 through the instance generator; sym on it;
    not (not b) = b; allT4 builds Pf4[EqJ N I plus0N];
    modus ponens and conjunction on typed theorems; refusals. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From BigStep Require identifiers lists department.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Meta Require m19.
From Reflect Require r85 r89 r91 r99 r100 r102.
From Reflect Require Import r1 r92 r97 r98 r101 r103 r104 r108 r109 r110 r111 r112.
Open Scope string_scope.

Local Notation PO4 := proof_ontology4.
Local Opaque qP dqP get_l get_r get_s equal get_par chkSF4 chkHF extQ4_1 subQF.

(** ** Generators as values *)
Ltac gen_typed C nm D Hrow Hc :=
  apply (infer_tag PO4 C nm C D); [apply concrete_is_self_typed, Hc|exact Hrow|];
  eapply BigStep.typing.app2; [apply guard_of_pair|];
  let G := fresh "G" in pose proof (guard1_spec C C) as G; destruct (combination_eq_dec C C); [exact G|contradiction].
Definition sym4_prf : Combination := 'tagged[Ct1 tm_sym, sym4_nm].
Definition pre4_prf : Combination := 'tagged[Ct2 tm_pre, pre4_nm].
Definition andI4_prf : Combination := 'tagged[Ct2 tm_andI, andI4_nm].
Definition mp4_prf : Combination := 'tagged[Ct2 tm_mp, mp4_nm].
Lemma sym4_typed : infer PO4 @ sym4_prf ==> Sm ('label[sym4_nm]).
Proof. unfold sym4_prf. gen_typed (Ct1 tm_sym) sym4_nm D_sym4 PO4_sym (Ct1_concrete tm_sym). Qed.
Lemma pre4_typed : infer PO4 @ pre4_prf ==> Sm ('label[pre4_nm]).
Proof. unfold pre4_prf. gen_typed (Ct2 tm_pre) pre4_nm D_pre4 PO4_pre (Ct2_concrete tm_pre). Qed.
Lemma andI4_typed : infer PO4 @ andI4_prf ==> Sm ('label[andI4_nm]).
Proof. unfold andI4_prf. gen_typed (Ct2 tm_andI) andI4_nm D_andI4 PO4_andI (Ct2_concrete tm_andI). Qed.
Lemma mp4_typed : infer PO4 @ mp4_prf ==> Sm ('label[mp4_nm]).
Proof. unfold mp4_prf. gen_typed (Ct2 tm_mp) mp4_nm D_mp4 PO4_mp (Ct2_concrete tm_mp). Qed.

Lemma gen1_eval : forall tm nm x r, 'tagged[Ct1 tm, nm] @ 'tagged['K1 x, Fk pf4_nm r]
  ==> 'tagged['K1 (subQ (Fk x Lf) (extT4 tm (L1 (dqT r)))), Fk pf4_nm (qT (chkH (L1 (dqT r)) (extT4 tm (L1 (dqT r)))))].
Proof. intros. apply tagged_eval, Ct_eval, gT1_eval. Qed.
Lemma gen2_eval : forall tm nm x1 r1 x2 r2, 'tagged[Ct2 tm, nm] @ ('tagged['K1 x1, Fk pf4_nm r1] '* 'tagged['K1 x2, Fk pf4_nm r2])
  ==> 'tagged['K1 (subQ (Fk x1 (Fk x2 Lf)) (extT4 tm (L2 (dqT r1) (dqT r2)))),
               Fk pf4_nm (qT (chkH (L2 (dqT r1) (dqT r2)) (extT4 tm (L2 (dqT r1) (dqT r2)))))].
Proof. intros. apply tagged_eval, Ct_eval, gT2_eval. Qed.

(** ** x = x + 0 *)
Definition p_x0 : Combination := 'tagged['K1 (qT r102.cert_x0'), pf4_name (EqJ sN 'I r102.plus0N)].
Theorem x_eq_x_plus_0_PO4 : infer PO4 @ p_x0 ==> Sm (Pf4 (EqJ sN 'I r102.plus0N)).
Proof. apply (Pf4_intro_O PO4 PO4_Pf); [exact cert_x0_check4|reflexivity]. Qed.

(** ** The instance at 1, through the instance generator *)
Definition c_one : Combination :=
  match r99.tinf r99.fuelT sU r100.one_map with Some t => r99.crt t | None => Lf end.
Lemma c_one_check4 : chkS4 c_one = TotJ sU r100.one_map sN.
Proof. vm_compute. reflexivity. Qed.
Definition p_one : Combination := 'tagged['K1 (qT c_one), pf4_name (TotJ sU r100.one_map sN)].
Lemma p_one_typed : infer PO4 @ p_one ==> Sm (Pf4 (TotJ sU r100.one_map sN)).
Proof. apply (Pf4_intro_O PO4 PO4_Pf); [exact c_one_check4|reflexivity]. Qed.

Definition p_x0_at1 : Combination :=
  'tagged['K1 (subQ (Fk (qT r102.cert_x0') (Fk (qT c_one) Lf))
                (extT4 tm_pre (L2 (EqJ sN 'I r102.plus0N) (TotJ sU r100.one_map sN)))),
          pf4_name (EqJ sU (comp 'I r100.one_map) (comp r102.plus0N r100.one_map))].
Lemma pre_x0_eval : pre4_prf @ (p_x0 '* p_one) ==> p_x0_at1.
Proof.
  pose proof (gen2_eval tm_pre pre4_nm (qT r102.cert_x0') (qT (EqJ sN 'I r102.plus0N)) (qT c_one)
    (qT (TotJ sU r100.one_map sN))) as E.
  rewrite !dqT_qT in E. rewrite T_pre in E by reflexivity. exact E.
Qed.
Theorem one_eq_one_plus_0_PO4 : pre4_prf @ (p_x0 '* p_one) ==> p_x0_at1 /\
  infer PO4 @ p_x0_at1 ==> Sm (Pf4 (EqJ sU (comp 'I r100.one_map) (comp r102.plus0N r100.one_map))).
Proof.
  split; [exact pre_x0_eval|].
  eapply (tp_sound PO4 proof_ontology4_sound);
    [apply pre4_typed|apply pair_typed; [exact x_eq_x_plus_0_PO4|exact p_one_typed]
    |apply (pre4_type_PO4 sN 'I r102.plus0N sU r100.one_map); reflexivity|exact pre_x0_eval].
Qed.

(** ** sym on x = x + 0 *)
Definition p_x0_sym : Combination :=
  'tagged['K1 (subQ (Fk (qT r102.cert_x0') Lf) (extT4 tm_sym (L1 (EqJ sN 'I r102.plus0N)))),
          pf4_name (EqJ sN r102.plus0N 'I)].
Lemma sym_x0_eval : sym4_prf @ p_x0 ==> p_x0_sym.
Proof.
  pose proof (gen1_eval tm_sym sym4_nm (qT r102.cert_x0') (qT (EqJ sN 'I r102.plus0N))) as E.
  rewrite !dqT_qT in E. rewrite T_sym in E by reflexivity. exact E.
Qed.
Theorem sym_example_PO4 : sym4_prf @ p_x0 ==> p_x0_sym /\ infer PO4 @ p_x0_sym ==> Sm (Pf4 (EqJ sN r102.plus0N 'I)).
Proof.
  split; [exact sym_x0_eval|].
  eapply (tp_sound PO4 proof_ontology4_sound);
    [apply sym4_typed|exact x_eq_x_plus_0_PO4|apply (sym4_type_PO4 sN 'I r102.plus0N); reflexivity|exact sym_x0_eval].
Qed.

(** ** not (not b) = b *)
Theorem not_not_PO4 : infer PO4 @ 'tagged['K1 (qT (r99.crt r100.pf_notnot)), pf4_name (EqJ sB (comp r100.notB r100.notB) 'I)]
  ==> Sm (Pf4 (EqJ sB (comp r100.notB r100.notB) 'I)).
Proof. apply (Pf4_intro_O PO4 PO4_Pf); [exact notnot_check4|reflexivity]. Qed.

(** ** allT4 builds Pf4[EqJ N I plus0N] *)
Lemma allT4_typed_PO4 : infer PO4 @ allT4 ==> Sm ('label[allT4_nm]).
Proof.
  apply (infer_tag PO4 allc4 allT4_nm allc4 D_allT4); [apply concrete_is_self_typed, allc4_concrete|exact PO4_allT4|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec allc4 allc4) as G. destruct (combination_eq_dec allc4 allc4); [exact G|contradiction].
Qed.
Definition arg0_4 : Combination := r85.cN '* (qT 'I '* qT r102.plus0N).
Theorem allT4_example_PO4 : exists w P,
  allT4 @ arg0_4 ==> w /\ infer PO4 @ w ==> Sm w /\ identifiers.decode_p @ w ==> Sm P /\
  infer PO4 @ p_x0 ==> Sm P.
Proof.
  exists (identifiers.code (Pf4 (EqJ sN 'I r102.plus0N))), (Pf4 (EqJ sN 'I r102.plus0N)).
  split; [apply allT4_eval|]. split.
  - eapply (tp_sound PO4 proof_ontology4_sound);
      [exact allT4_typed_PO4
      |apply concrete_is_self_typed, r85.arg_concrete, r85.cN_concrete
      |apply allT4_type_PO4
      |apply allT4_eval].
  - split; [apply identifiers.decode_p_code|exact x_eq_x_plus_0_PO4].
Qed.

(** ** Modus ponens on typed theorems:  b && tt == b  and  (b && tt == b) => (not (not b) == b)
    give  not (not b) == b *)
Definition p_P1 : Combination := 'tagged['K1 (qT cP1), pf4_name (ThmJ sB P1)].
Definition p_P2 : Combination := 'tagged['K1 (qT cP2), pf4_name (ThmJ sB P2)].
Lemma p_P1_typed : infer PO4 @ p_P1 ==> Sm (Pf4 (ThmJ sB P1)).
Proof. apply (Pf4_intro_O PO4 PO4_Pf); [exact cP1_check4|reflexivity]. Qed.
Lemma p_P2_typed : infer PO4 @ p_P2 ==> Sm (Pf4 (ThmJ sB P2)).
Proof. apply (Pf4_intro_O PO4 PO4_Pf); [exact cP2_check4|reflexivity]. Qed.

Definition p_Q1 : Combination :=
  'tagged['K1 (subQ (Fk (qT cP1) (Fk (qT cP2) Lf)) (extT4 tm_mp (L2 (ThmJ sB P1) (ThmJ sB P2)))),
          pf4_name (ThmJ sB Q1)].
Lemma mp_eval_PO4 : mp4_prf @ (p_P1 '* p_P2) ==> p_Q1.
Proof.
  pose proof (gen2_eval tm_mp mp4_nm (qT cP1) (qT (ThmJ sB P1)) (qT cP2) (qT (ThmJ sB P2))) as E.
  rewrite !dqT_qT in E. unfold P2 in E. rewrite T_mp in E by reflexivity. exact E.
Qed.
Lemma mp4_P1P2_type : tp PO4 @ 'label[mp4_nm] @r (Pf4 (ThmJ sB P1) '* Pf4 (ThmJ sB P2)) ==> Sm (Pf4 (ThmJ sB Q1)).
Proof. exact (mp4_type_PO4 sB P1 Q1 eq_refl). Qed.
Theorem mp_example_PO4 : infer_expression PO4 @ (mp4_prf @ (p_P1 '* p_P2)) ==> Sm (Pf4 (ThmJ sB Q1)) /\
  mp4_prf @ (p_P1 '* p_P2) ==> p_Q1 /\ infer PO4 @ p_Q1 ==> Sm (Pf4 (ThmJ sB Q1)).
Proof.
  split; [|split; [exact mp_eval_PO4|]].
  - eapply ie_fork; [apply ie_stem, mp4_typed|apply ie_stem, pair_typed; [exact p_P1_typed|exact p_P2_typed]
      |exact mp4_P1P2_type].
  - eapply (tp_sound PO4 proof_ontology4_sound);
      [apply mp4_typed|apply pair_typed; [exact p_P1_typed|exact p_P2_typed]|exact mp4_P1P2_type|exact mp_eval_PO4].
Qed.
(** and the typed theorem is true: not (not b) == b returns tt at both booleans *)
Corollary Q1_true_PO4 : forall a, vals sB a -> Q1 @ a ==> tt.
Proof.
  destruct (Thm4_sound PO4 (proj2 proof_ontology4_instance) p_Q1 sB Q1 (proj2 (proj2 mp_example_PO4))) as [_ K].
  exact K.
Qed.

(** ** Conjunction on typed theorems: P1 and (the mp result) Q1 *)
Definition p_andQ : Combination :=
  'tagged['K1 (subQ (Fk (qT cP1) (Fk (subQ (Fk (qT cP1) (Fk (qT cP2) Lf)) (extT4 tm_mp (L2 (ThmJ sB P1) (ThmJ sB P2)))) Lf))
                (extT4 tm_andI (L2 (ThmJ sB P1) (ThmJ sB Q1)))),
          pf4_name (ThmJ sB (andP P1 Q1))].
Lemma andI_eval_PO4 : andI4_prf @ (p_P1 '* p_Q1) ==> p_andQ.
Proof.
  pose proof (gen2_eval tm_andI andI4_nm (qT cP1) (qT (ThmJ sB P1))
    (subQ (Fk (qT cP1) (Fk (qT cP2) Lf)) (extT4 tm_mp (L2 (ThmJ sB P1) (ThmJ sB P2)))) (qT (ThmJ sB Q1))) as E.
  rewrite !dqT_qT in E. rewrite T_andI in E by reflexivity. exact E.
Qed.
Lemma andI4_P1Q1_type : tp PO4 @ 'label[andI4_nm] @r (Pf4 (ThmJ sB P1) '* Pf4 (ThmJ sB Q1)) ==> Sm (Pf4 (ThmJ sB (andP P1 Q1))).
Proof. exact (andI4_type_PO4 sB P1 Q1 eq_refl). Qed.
Theorem andI_example_PO4 : infer_expression PO4 @ (andI4_prf @ (p_P1 '* p_Q1)) ==> Sm (Pf4 (ThmJ sB (andP P1 Q1))) /\
  andI4_prf @ (p_P1 '* p_Q1) ==> p_andQ /\ infer PO4 @ p_andQ ==> Sm (Pf4 (ThmJ sB (andP P1 Q1))).
Proof.
  pose proof (proj2 (proj2 mp_example_PO4)) as HQ.
  split; [|split; [exact andI_eval_PO4|]].
  - eapply ie_fork; [apply ie_stem, andI4_typed|apply ie_stem, pair_typed; [exact p_P1_typed|exact HQ]
      |exact andI4_P1Q1_type].
  - eapply (tp_sound PO4 proof_ontology4_sound);
      [apply andI4_typed|apply pair_typed; [exact p_P1_typed|exact HQ]|exact andI4_P1Q1_type|exact andI_eval_PO4].
Qed.

(** ** Refusals *)
(** trans of x = x + 0 with itself: the middles differ, no type. *)
Theorem trans_x0_x0_refused_PO4 :
  tp PO4 @ 'label[tr4_nm] @r (Pf4 (EqJ sN 'I r102.plus0N) '* Pf4 (EqJ sN 'I r102.plus0N)) ==> Lf.
Proof.
  apply (trans4_mismatch_PO4 sN 'I r102.plus0N sN 'I r102.plus0N).
  intro E. vm_compute in E. discriminate E.
Qed.
(** x = x + 0 instantiated through () |-> tt, which lands in B, not N: no type. *)
Theorem instance_tt_refused_PO4 :
  tp PO4 @ 'label[pre4_nm] @r (Pf4 (EqJ sN 'I r102.plus0N) '* Pf4 (TotJ sU ('K1 tt) sB)) ==> Lf.
Proof. apply (instance4_refusal_PO4 sN 'I r102.plus0N sU ('K1 tt) sB). discriminate. Qed.
(** mp with a mismatched antecedent: a theorem of Q1 and the implication P1 => Q1 *)
Theorem mp_mismatch_refused_PO4 :
  tp PO4 @ 'label[mp4_nm] @r (Pf4 (ThmJ sB Q1) '* Pf4 (ThmJ sB P2)) ==> Lf.
Proof.
  apply (mp4_refusal_PO4 sB Q1 sB P1 Q1). intro E. apply (f_equal snd) in E. cbn [snd] in E.
  assert (D : ceq P1 Q1 = false) by (vm_compute; reflexivity). rewrite E in D.
  rewrite (proj2 (ceq_iff Q1 Q1) eq_refl) in D. discriminate.
Qed.
(** andI at different sorts: P1 at B, T at N *)
Theorem andI_sorts_refused_PO4 :
  tp PO4 @ 'label[andI4_nm] @r (Pf4 (ThmJ sB P1) '* Pf4 (ThmJ sN T)) ==> Lf.
Proof. apply (andI4_refusal_PO4 sB P1 sN T). discriminate. Qed.
(** no value proves the proposition I (b itself) at B *)
Theorem no_thm_I_PO4 : forall v, ~ infer PO4 @ v ==> Sm (Pf4 (ThmJ sB 'I)).
Proof.
  intros v H. destruct (Thm4_sound PO4 (proj2 proof_ontology4_instance) v sB 'I H) as [_ K].
  pose proof (K ff vals_ff) as Hf. apply I_iff in Hf.
  assert (D : ceq tt ff = false) by (vm_compute; reflexivity). rewrite Hf in D.
  rewrite (proj2 (ceq_iff ff ff) eq_refl) in D. discriminate.
Qed.
(** x + 0 = succ x has no value *)
Theorem plus0_succ_empty_PO4 : forall v, ~ infer PO4 @ v ==> Sm (Pf4 (EqJ sN r102.plus0N m19.sucp)).
Proof.
  intros v H. apply proof_ontology4_logically_sound in H as [H _]. cbn [holdsJ] in H.
  pose proof (agreeS_trans _ _ _ _ r102.x_eq_x_plus_0 H) as K. apply agreeS_N_agree in K.
  assert (Hz : 'I @ zero ==> zero) by (apply I_iff; reflexivity).
  pose proof (proj1 (K 0 zero) Hz) as Hs. cbn [department.numeral] in Hs.
  pose proof (eval_deterministic _ _ Hs _ (m19.sucp_eval zero)) as E. unfold succ, zero in E. discriminate.
Qed.
Theorem allT4_bool_refused_PO4 : tp PO4 @ 'label[allT4_nm] @r (Lf '* (qT 'I '* qT 'I)) ==> Lf.
Proof. apply allT4_refuses_PO4. intro E. pose proof r85.cN_concrete. unfold r85.cN in E. discriminate. Qed.

From Stdlib Require Import NArith.
Eval vm_compute in [r99.nsize (Ct2 tm_mp); r99.nsize (Ct2 tm_andI); r99.nsize (Ct1 tm_sym); r99.nsize (Ct2 tm_pre);
  r99.nsize (dqT (subQ (Fk (qT cP1) (Fk (qT cP2) Lf)) (extT4 tm_mp (L2 (ThmJ sB P1) (ThmJ sB P2)))))].

Definition r113_results := (x_eq_x_plus_0_PO4, one_eq_one_plus_0_PO4, sym_example_PO4, not_not_PO4,
  allT4_example_PO4, mp_example_PO4, Q1_true_PO4, andI_example_PO4,
  (trans_x0_x0_refused_PO4, instance_tt_refused_PO4, mp_mismatch_refused_PO4, andI_sorts_refused_PO4,
   no_thm_I_PO4, plus0_succ_empty_PO4, allT4_bool_refused_PO4)).
Print Assumptions r113_results.
