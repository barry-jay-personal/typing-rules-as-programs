(** * r118 (2026-12-04): examples of the rule generators at proof_ontology5.
    - reflexivity at the program plus0N (rule 0, no premise):  plus0N = plus0N at N;
    - congruence (rule 4, congSR, parameter u = K1 succ, not in the premise):
        from x = x + 0, succ o I = succ o (x + 0) at N;
    - a law (rule 11, fstpr, parameter f = K1 tt, not in the premise):
        from one_map total U -> N, fst o (pr (K1 tt) one_map) = K1 tt at U;
    - a two-premise rule (rule 26, tpr): from one_map total twice, pr one_map one_map total U -> N * N;
    - refusals: rule0 at sym (which has a premise), rule2 at trans with mismatched middles.
    Each is typed by infer_expression, evaluated, and its value typed. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From BigStep Require identifiers lists department.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Meta Require m19.
From Reflect Require r85 r89 r91 r99 r100 r102.
From Reflect Require Import r1 r92 r97 r98 r101 r103 r104 r108 r109 r110 r111 r112 r113 r114 r115 r116 r117.
Open Scope string_scope.

Local Notation PO5 := proof_ontology5.
Local Opaque qP dqP get_l get_r get_s equal get_par chkSF4 chkHF extQ4_1 subQF.

Lemma PO5_r0 : PO5 @ rule0_nm @r tp PO5 ==> Sm D_rule0. Proof. exact (proj1 (proj2 proof_ontology5_declares)). Qed.
Lemma PO5_r1 : PO5 @ rule1_nm @r tp PO5 ==> Sm D_rule1.
Proof. exact (proj1 (proj2 (proj2 proof_ontology5_declares))). Qed.
Lemma PO5_r2 : PO5 @ rule2_nm @r tp PO5 ==> Sm D_rule2.
Proof. exact (proj2 (proj2 (proj2 proof_ontology5_declares))). Qed.
Lemma quote_typed : forall X, infer PO5 @ qT X ==> Sm (qT X).
Proof. intros X. apply concrete_is_self_typed, qT_concrete. Qed.
Lemma p_x0_typed5 : infer PO5 @ p_x0 ==> Sm (Pf4 (EqJ sN 'I r102.plus0N)).
Proof. apply (Pf4_intro_O PO5 PO5_Pf); [exact cert_x0_check4|reflexivity]. Qed.
Lemma p_one_typed5 : infer PO5 @ p_one ==> Sm (Pf4 (TotJ sU r100.one_map sN)).
Proof. apply (Pf4_intro_O PO5 PO5_Pf); [exact c_one_check4|reflexivity]. Qed.

(** ** Reflexivity at a program: rule 0, parameters [N; plus0N] *)
Definition X_refl : Combination := Fk (tg 0) (r99.tup [sN; r102.plus0N]).
Definition J_refl : Combination := EqJ sN r102.plus0N r102.plus0N.
Lemma rule_refl : ruleV4 (tg 0) (r99.tup [sN; r102.plus0N]) = RJ Lf Lf J_refl. Proof. vm_compute. reflexivity. Qed.
Definition p_refl : Combination := 'tagged['K1 (subQ Lf (rnode (tg 0) (r99.tup [sN; r102.plus0N]) Lf Lf)), pf4_name J_refl].
Lemma refl_eval : rule0_prf @ qT X_refl ==> p_refl.
Proof.
  pose proof (rule0_eval (tg 0) (r99.tup [sN; r102.plus0N])) as E.
  rewrite (chk_rnode_ok Lf _ _ Lf Lf Lf Lf J_refl rule_refl eq_refl eq_refl) in E. exact E.
Qed.
Lemma refl_type : tp PO5 @ 'label[rule0_nm] @r qT X_refl ==> Sm (Pf4 J_refl).
Proof. exact (rule0_type PO5 PO5_r0 _ _ _ rule_refl). Qed.
Theorem refl_example : infer_expression PO5 @ (rule0_prf @ qT X_refl) ==> Sm (Pf4 J_refl) /\
  rule0_prf @ qT X_refl ==> p_refl /\ infer PO5 @ p_refl ==> Sm (Pf4 J_refl).
Proof.
  split; [|split; [exact refl_eval|]].
  - eapply ie_fork; [apply ie_stem, (rule0_typed PO5 PO5_r0)|apply ie_stem, quote_typed|exact refl_type].
  - eapply (tp_sound PO5 proof_ontology5_sound);
      [apply (rule0_typed PO5 PO5_r0)|apply quote_typed|exact refl_type|exact refl_eval].
Qed.

(** ** Congruence: rule 4 (congSR), parameters [N; K1 succ; I; plus0N]; premise x = x + 0 *)
Definition P_cong : Combination := r99.tup [sN; 'K1 m19.sucp; 'I; r102.plus0N].
Definition J_cong : Combination := EqJ sN (comp m19.sucp 'I) (comp m19.sucp r102.plus0N).
Lemma rule_cong : ruleV4 (tg 4) P_cong = RJ (EqJ sN 'I r102.plus0N) Lf J_cong. Proof. vm_compute. reflexivity. Qed.
Definition p_cong : Combination :=
  'tagged['K1 (subQ (Fk (qT r102.cert_x0') Lf) (rnode (tg 4) P_cong (hole 0) Lf)), pf4_name J_cong].
Lemma cong_eval : rule1_prf @ (qT (Fk (tg 4) P_cong) '* p_x0) ==> p_cong.
Proof.
  pose proof (rule1_eval (tg 4) P_cong (qT r102.cert_x0') (qT (EqJ sN 'I r102.plus0N))) as E.
  rewrite dqT_qT in E.
  rewrite (chk_rnode_ok (L1 (EqJ sN 'I r102.plus0N)) (tg 4) P_cong (hole 0) Lf _ _ J_cong rule_cong (premOK_self _) eq_refl) in E. exact E.
Qed.
Lemma cong_type : tp PO5 @ 'label[rule1_nm] @r (qT (Fk (tg 4) P_cong) '* Pf4 (EqJ sN 'I r102.plus0N)) ==> Sm (Pf4 J_cong).
Proof. exact (rule1_type PO5 PO5_r1 _ _ _ _ _ rule_cong (premOK_self _)). Qed.
Theorem cong_example : infer_expression PO5 @ (rule1_prf @ (qT (Fk (tg 4) P_cong) '* p_x0)) ==> Sm (Pf4 J_cong) /\
  rule1_prf @ (qT (Fk (tg 4) P_cong) '* p_x0) ==> p_cong /\ infer PO5 @ p_cong ==> Sm (Pf4 J_cong).
Proof.
  split; [|split; [exact cong_eval|]].
  - eapply ie_fork; [apply ie_stem, (rule1_typed PO5 PO5_r1)
      |apply ie_stem, pair_typed; [apply quote_typed|exact p_x0_typed5]|exact cong_type].
  - eapply (tp_sound PO5 proof_ontology5_sound);
      [apply (rule1_typed PO5 PO5_r1)|apply pair_typed; [apply quote_typed|exact p_x0_typed5]|exact cong_type
      |exact cong_eval].
Qed.

(** ** A law: rule 11 (fstpr), parameters [U; N; K1 tt; one_map]; premise one_map total U -> N *)
Definition P_fst : Combination := r99.tup [sU; sN; 'K1 tt; r100.one_map].
Definition J_fst : Combination := EqJ sU (comp 'fst (pr ('K1 tt) r100.one_map)) ('K1 tt).
Lemma rule_fst : ruleV4 (tg 11) P_fst = RJ (TotJ sU r100.one_map sN) Lf J_fst. Proof. vm_compute. reflexivity. Qed.
Definition p_fst : Combination :=
  'tagged['K1 (subQ (Fk (qT c_one) Lf) (rnode (tg 11) P_fst (hole 0) Lf)), pf4_name J_fst].
Lemma fst_eval : rule1_prf @ (qT (Fk (tg 11) P_fst) '* p_one) ==> p_fst.
Proof.
  pose proof (rule1_eval (tg 11) P_fst (qT c_one) (qT (TotJ sU r100.one_map sN))) as E.
  rewrite dqT_qT in E.
  rewrite (chk_rnode_ok (L1 (TotJ sU r100.one_map sN)) (tg 11) P_fst (hole 0) Lf _ _ J_fst rule_fst (premOK_self _) eq_refl) in E. exact E.
Qed.
Lemma fst_type : tp PO5 @ 'label[rule1_nm] @r (qT (Fk (tg 11) P_fst) '* Pf4 (TotJ sU r100.one_map sN)) ==> Sm (Pf4 J_fst).
Proof. exact (rule1_type PO5 PO5_r1 _ _ _ _ _ rule_fst (premOK_self _)). Qed.
Theorem law_example : infer_expression PO5 @ (rule1_prf @ (qT (Fk (tg 11) P_fst) '* p_one)) ==> Sm (Pf4 J_fst) /\
  rule1_prf @ (qT (Fk (tg 11) P_fst) '* p_one) ==> p_fst /\ infer PO5 @ p_fst ==> Sm (Pf4 J_fst).
Proof.
  split; [|split; [exact fst_eval|]].
  - eapply ie_fork; [apply ie_stem, (rule1_typed PO5 PO5_r1)
      |apply ie_stem, pair_typed; [apply quote_typed|exact p_one_typed5]|exact fst_type].
  - eapply (tp_sound PO5 proof_ontology5_sound);
      [apply (rule1_typed PO5 PO5_r1)|apply pair_typed; [apply quote_typed|exact p_one_typed5]|exact fst_type
      |exact fst_eval].
Qed.

(** ** Two premises: rule 26 (tpr), parameters [U; N; N; one_map; one_map] *)
Definition P_tpr : Combination := r99.tup [sU; sN; sN; r100.one_map; r100.one_map].
Definition J_tpr : Combination := TotJ sU (pr r100.one_map r100.one_map) (Fk sN sN).
Lemma rule_tpr : ruleV4 (tg 26) P_tpr = RJ (TotJ sU r100.one_map sN) (TotJ sU r100.one_map sN) J_tpr.
Proof. vm_compute. reflexivity. Qed.
Definition p_tpr : Combination :=
  'tagged['K1 (subQ (Fk (qT c_one) (Fk (qT c_one) Lf)) (rnode (tg 26) P_tpr (hole 0) (hole 1))), pf4_name J_tpr].
Lemma tpr_eval : rule2_prf @ (qT (Fk (tg 26) P_tpr) '* (p_one '* p_one)) ==> p_tpr.
Proof.
  pose proof (rule2_eval (tg 26) P_tpr (qT c_one) (qT (TotJ sU r100.one_map sN)) (qT c_one)
    (qT (TotJ sU r100.one_map sN))) as E.
  rewrite !dqT_qT in E.
  rewrite (chk_rnode_ok (L2 (TotJ sU r100.one_map sN) (TotJ sU r100.one_map sN)) (tg 26) P_tpr (hole 0) (hole 1) _ _ J_tpr rule_tpr (premOK_self _) (premOK_self _)) in E. exact E.
Qed.
Lemma tpr_type : tp PO5 @ 'label[rule2_nm] @r (qT (Fk (tg 26) P_tpr) '*
  (Pf4 (TotJ sU r100.one_map sN) '* Pf4 (TotJ sU r100.one_map sN))) ==> Sm (Pf4 J_tpr).
Proof. exact (rule2_type PO5 PO5_r2 _ _ _ _ _ _ _ rule_tpr (premOK_self _) (premOK_self _)). Qed.
Theorem tpr_example :
  infer_expression PO5 @ (rule2_prf @ (qT (Fk (tg 26) P_tpr) '* (p_one '* p_one))) ==> Sm (Pf4 J_tpr) /\
  rule2_prf @ (qT (Fk (tg 26) P_tpr) '* (p_one '* p_one)) ==> p_tpr /\ infer PO5 @ p_tpr ==> Sm (Pf4 J_tpr).
Proof.
  assert (A : infer PO5 @ (qT (Fk (tg 26) P_tpr) '* (p_one '* p_one))
    ==> Sm (qT (Fk (tg 26) P_tpr) '* (Pf4 (TotJ sU r100.one_map sN) '* Pf4 (TotJ sU r100.one_map sN))))
    by (apply pair_typed; [apply quote_typed|apply pair_typed; exact p_one_typed5]).
  split; [|split; [exact tpr_eval|]].
  - eapply ie_fork; [apply ie_stem, (rule2_typed PO5 PO5_r2)|apply ie_stem, A|exact tpr_type].
  - eapply (tp_sound PO5 proof_ontology5_sound); [apply (rule2_typed PO5 PO5_r2)|exact A|exact tpr_type|exact tpr_eval].
Qed.

(** ** Refusals: no type *)
(** rule0 at sym, which has a premise *)
Theorem rule0_sym_refused : tp PO5 @ 'label[rule0_nm] @r qT (Fk (tg 1) (r99.tup [sN; 'I; r102.plus0N])) ==> Lf.
Proof. apply (rule0_refuses PO5 PO5_r0). vm_compute. reflexivity. Qed.
(** rule2 at trans, x = x + 0 twice: the middles differ *)
Theorem rule2_trans_refused : tp PO5 @ 'label[rule2_nm] @r
  (qT (Fk (tg 2) (r99.tup [sN; 'I; r102.plus0N; r102.plus0N])) '*
   (Pf4 (EqJ sN 'I r102.plus0N) '* Pf4 (EqJ sN 'I r102.plus0N))) ==> Lf.
Proof. apply (rule2_refuses PO5 PO5_r2). vm_compute. reflexivity. Qed.

From Stdlib Require Import NArith.
Eval vm_compute in [r99.nsize (qT X_refl); r99.nsize (qT (Fk (tg 4) P_cong)); r99.nsize p_refl; r99.nsize p_cong;
  r99.nsize p_fst; r99.nsize p_tpr].

Definition r118_results := (refl_example, cong_example, law_example, tpr_example, rule0_sym_refused,
  rule2_trans_refused).
Print Assumptions r118_results.
