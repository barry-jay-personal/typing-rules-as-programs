(** * r89 (2026-12-04): one ontology for all the logical machinery, proved sound.
    proof_ontology declares, together:
      - two families: ProofB[S] (r77's guard, under r87's name 90) and E[f,g] (r72);
      - ten rows: PropT, Thm2, concl (r82), andI, mp (r83), the four typed rules
        over ProofB, sym, trans (r87), ind, inst (r88), and the type former allT (r85).
    proof_ontology_sound proves it sound from the declaration lemmas, each used
    under the hypotheses that the ontology discharges.  The type theorems of the
    rules and generators, the logical soundness of the three kinds of evidence
    (ProofB, Thm2, E), and one example per rule kind are restated at it. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From BigStep Require identifiers lists department.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r63 r64 r65 r66 r67 r71
  r73 r74 r75 r76 r77 r82 r83 r87 r88.
From Reflect Require r1 r4 r72 r85.
Open Scope string_scope.

Local Notation L := BigStep.functions.left_of.
Local Notation R := BigStep.functions.right_of.

Local Opaque qP dqP get_l get_r get_s equal chkBP get_par swn_prog trn_prog indBP prsLP mapcpP instOKBP
  newS_prog pu1P pu2P r3P propchk thmchk.

(** ** The ontology *)
Definition rows_PO : list (Combination * Combination) :=
  [(propq_nm, D_prop); (thm2_nm, D_thm2); (concl_nm, D_concl); (andI_nm, D_andI); (mp_nm, D_mp);
   (symB_nm, D_symB); (trB_nm, D_trB); (indB_nm, D_indB); (instB_nm, D_instB); (r85.allT_nm, r85.D_allT)].
Definition proof_ontology : Combination := alt pB_entry (alt r72.e_entry (rows rows_PO)).
Local Notation PO := proof_ontology.

(** All twelve names are distinct: ten row names and the two family heads. *)
Lemma PO_names_distinct : NoDup [propq_nm; thm2_nm; concl_nm; andI_nm; mp_nm; symB_nm; trB_nm; indB_nm;
  instB_nm; r85.allT_nm; r72.e_nm; pB_nm].
Proof.
  repeat constructor; cbn [In]; intro H;
  repeat (destruct H as [H|H]; [discriminate H|]); exact H.
Qed.

Lemma lookup_In : forall rs n D, lookup rs n = Some D -> In (n, D) rs.
Proof.
  induction rs as [|[m D'] rs IH]; intros n D H; cbn [lookup] in H; [discriminate|].
  destruct (combination_eq_dec m n) as [<-|]; [injection H as <-; left; reflexivity|right; apply IH, H].
Qed.

Lemma rows_PO_stem : forall n D, In (n, D) rows_PO -> exists k, n = Nat.iter k Sm Lf.
Proof.
  intros n D H. unfold rows_PO in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as <- _; eexists; reflexivity|]); contradiction.
Qed.

Lemma iter_not_fork : forall k a b, Nat.iter k Sm Lf <> Fk a b.
Proof. intros [|k] a b E; discriminate E. Qed.

Lemma e_entry_partial : forall n, exists p, r72.e_entry @ n ==> p.
Proof.
  intros n. destruct (par_of r72.e_nm n) as [r|] eqn:E.
  - apply par_of_some in E. subst n.
    destruct (appl_inv _ _ _ _ (r72.e_entry_hit r Lf)) as [p [Hp _]]. eexists; exact Hp.
  - destruct (appl_inv _ _ _ _ (r85.e_entry_miss n Lf E)) as [p [Hp _]]. eexists; exact Hp.
Qed.

Lemma rows_partial : forall n, exists p, rows rows_PO @ n ==> p.
Proof.
  intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_PO n Lf)) as [p [Hp _]]. eexists; exact Hp.
Qed.

Lemma PO_pB : forall r, PO @ Fk pB_nm r @r tp PO ==> Sm (D_prfB r).
Proof.
  intros r. unfold proof_ontology. apply alt_some; [apply pB_entry_hit|].
  apply lists.alt_partial, e_entry_partial.
Qed.

Lemma PO_E : forall r, PO @ Fk r72.e_nm r @r tp PO ==> Sm (r72.D_E r).
Proof.
  intros r. unfold proof_ontology. apply alt_none; [apply pB_entry_miss; reflexivity|].
  apply alt_some; [apply r72.e_entry_hit|apply rows_partial].
Qed.

Lemma PO_row : forall n D, lookup rows_PO n = Some D -> PO @ n @r tp PO ==> Sm D.
Proof.
  intros n D H. destruct (rows_PO_stem n D (lookup_In _ _ _ H)) as [k ->].
  unfold proof_ontology. apply alt_none; [apply pB_entry_miss; destruct k; reflexivity|].
  apply alt_none; [apply r85.e_entry_miss; destruct k; reflexivity|].
  pose proof (rows_spec rows_PO (Nat.iter k Sm Lf) (tp PO)) as Rr. rewrite H in Rr. exact Rr.
Qed.

Lemma PO_inv : forall n D, PO @ n @r tp PO ==> Sm D ->
  (exists r, n = Fk pB_nm r /\ D = D_prfB r) \/ (exists r, n = Fk r72.e_nm r /\ D = r72.D_E r) \/
  lookup rows_PO n = Some D.
Proof.
  intros n D H; unfold proof_ontology in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - inversion E; subst; left; eapply pB_entry_inv; exact H1.
  - right. destruct (alt_inv _ _ _ _ _ H2) as [[D' [H3 E]]|[[H3 H4]|[x [y [_ E]]]]]; [|..|discriminate].
    + inversion E; subst; left; eapply r72.e_entry_inv; exact H3.
    + right. pose proof (eval_deterministic _ _ H4 _ (rows_spec _ n _)) as E.
      destruct (lookup rows_PO n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

(** The rows *)
Lemma PO_prop : PO @ propq_nm @r tp PO ==> Sm D_prop. Proof. apply PO_row; reflexivity. Qed.
Lemma PO_thm2 : PO @ thm2_nm @r tp PO ==> Sm D_thm2. Proof. apply PO_row; reflexivity. Qed.
Lemma PO_concl : PO @ concl_nm @r tp PO ==> Sm D_concl. Proof. apply PO_row; reflexivity. Qed.
Lemma PO_andI : PO @ andI_nm @r tp PO ==> Sm D_andI. Proof. apply PO_row; reflexivity. Qed.
Lemma PO_mp : PO @ mp_nm @r tp PO ==> Sm D_mp. Proof. apply PO_row; reflexivity. Qed.
Lemma PO_sym : PO @ symB_nm @r tp PO ==> Sm D_symB. Proof. apply PO_row; reflexivity. Qed.
Lemma PO_trans : PO @ trB_nm @r tp PO ==> Sm D_trB. Proof. apply PO_row; reflexivity. Qed.
Lemma PO_ind : PO @ indB_nm @r tp PO ==> Sm D_indB. Proof. apply PO_row; reflexivity. Qed.
Lemma PO_inst : PO @ instB_nm @r tp PO ==> Sm D_instB. Proof. apply PO_row; reflexivity. Qed.
Lemma PO_allT : PO @ r85.allT_nm @r tp PO ==> Sm r85.D_allT. Proof. apply PO_row; reflexivity. Qed.

(** The hypotheses of the declaration lemmas *)
Lemma PO_HO : forall r D, PO @ Fk pB_nm r @r tp PO ==> Sm D -> D = D_prfB r.
Proof. intros r D H. pose proof (eval_deterministic _ _ H _ (PO_pB r)) as E. injection E as ->. reflexivity. Qed.
Lemma PO_HOt : forall D, PO @ thm2_nm @r tp PO ==> Sm D -> D = D_thm2.
Proof. intros D H. pose proof (eval_deterministic _ _ H _ PO_thm2) as E. injection E as ->. reflexivity. Qed.

(** ** Soundness of the one ontology *)
Theorem proof_ontology_sound : ontology_sound proof_ontology.
Proof.
  intros n D H. destruct (PO_inv n D H) as [[r [-> ->]]|[[r [-> ->]]|HL]];
    [apply pB_decl_sound|apply r72.e_decl_sound|].
  apply lookup_In in HL. unfold rows_PO in HL. cbn [In] in HL.
  repeat (destruct HL as [HL|HL]; [injection HL as <- <-|]); [..|contradiction].
  - apply prop_decl_sound.
  - apply thm2_decl_sound.
  - apply concl_decl_sound_O; [exact PO_HOt|exact PO_prop].
  - apply andI_decl_sound, PO_thm2.
  - apply mp_decl_sound, PO_thm2.
  - apply symB_decl_sound; [exact PO_HO|exact PO_pB].
  - apply trB_decl_sound; [exact PO_HO|exact PO_pB].
  - apply indB_decl_sound; [exact PO_HO|exact PO_pB].
  - apply instB_decl_sound; [exact PO_HO|exact PO_pB].
  - apply r85.allT_decl_sound.
Qed.

(** ** Type theorems at proof_ontology *)
Theorem sym_type_PO : forall A B N,
  tp PO @ 'label[symB_nm] @r ProofB (Fk (Fk A B) N) ==> Sm (ProofB (Fk (Fk B A) N)).
Proof.
  intros A B N. eapply tp_abs; [exact PO_sym|]. apply elim_of_fwd.
  pose proof (sym_elimB_ok symB_nm (tp PO) (ProofB (Fk (Fk A B) N))) as E.
  rewrite symEB_at in E. exact E.
Qed.

Theorem trans_type_PO : forall A B D N,
  tp PO @ 'label[trB_nm] @r (ProofB (Fk (Fk A B) N) '* ProofB (Fk (Fk B D) N)) ==> Sm (ProofB (Fk (Fk A D) N)).
Proof.
  intros A B D N. eapply tp_abs; [exact PO_trans|]. apply elim_of_fwd.
  pose proof (tr_elimB_ok trB_nm (tp PO) (ProofB (Fk (Fk A B) N) '* ProofB (Fk (Fk B D) N))) as E.
  rewrite trEB_at in E. exact E.
Qed.

Theorem ind_type_PO : forall f G H ps Lx, indBTs ps = true ->
  tp PO @ 'label[indB_nm] @r (ProofB (baseL f G ps Lx) '* ProofB (stepL f H ps Lx))
    ==> Sm (ProofB (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (Sm (Fk (Sm Lf) Lx)))).
Proof.
  intros f G H ps Lx Hi. eapply tp_abs; [exact PO_ind|]. apply elim_of_fwd.
  pose proof (ind_elimB_ok indB_nm (tp PO) (ProofB (baseL f G ps Lx) '* ProofB (stepL f H ps Lx))) as E.
  rewrite (indEB_at f G H ps Lx Hi) in E. exact E.
Qed.

Theorem inst_type_PO : forall A B N T M, nofk N = true -> nofk M = true -> instOKB T N M = true ->
  tp PO @ 'label[instB_nm] @r (ProofB (Fk (Fk A B) N) '* (qT T '* qT M))
    ==> Sm (ProofB (Fk (Fk (cpT A T) (cpT B T)) M)).
Proof.
  intros A B N T M HN HM HI. eapply tp_abs; [exact PO_inst|]. apply elim_of_fwd.
  pose proof (inst_elimB_ok instB_nm (tp PO) (ProofB (Fk (Fk A B) N) '* (qT T '* qT M))) as E.
  rewrite instEB_at, HN, HM, HI in E. exact E.
Qed.

Theorem andI_type_PO : tp PO @ 'label[andI_nm] @r (Thm2 '* Thm2) ==> Sm Thm2.
Proof.
  eapply tp_abs; [exact PO_andI|]. apply elim_of_fwd.
  pose proof (pair_elim_ok andI_nm (tp PO) (Thm2 '* Thm2)) as E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction].
Qed.

Theorem mp_type_PO : tp PO @ 'label[mp_nm] @r (Thm2 '* Thm2) ==> Sm Thm2.
Proof.
  eapply tp_abs; [exact PO_mp|]. apply elim_of_fwd.
  pose proof (pair_elim_ok mp_nm (tp PO) (Thm2 '* Thm2)) as E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction].
Qed.

Theorem concl_type_PO : tp PO @ 'label[concl_nm] @r Thm2 ==> Sm PropT.
Proof.
  eapply tp_abs; [exact PO_concl|]. apply elim_of_fwd.
  pose proof (concl_elim_ok concl_nm (tp PO) Thm2) as E. unfold conclE in E.
  destruct (combination_eq_dec Thm2 Thm2) as [_|n]; [exact E|contradiction].
Qed.

Theorem allT_type_PO : forall f g,
  tp PO @ 'label[r85.allT_nm] @r (r85.cN '* (qT f '* qT g)) ==> Sm (identifiers.code (r72.E f g)).
Proof.
  intros f g. eapply tp_abs; [exact PO_allT|]. apply elim_of_fwd.
  pose proof (r85.allT_elim_ok r85.allT_nm (tp PO) (r85.cN '* (qT f '* qT g))) as E0.
  rewrite r85.allE_at in E0. destruct (combination_eq_dec r85.cN r85.cN) as [_|n]; [exact E0|contradiction].
Qed.

(** ** Logical soundness: what a value of each kind of evidence means *)
Theorem proof_ontology_logically_sound :
  (forall v A B N, infer PO @ v ==> Sm (ProofB (Fk (Fk A B) N)) -> holdsB N A B) /\
  (forall v, infer PO @ v ==> Sm Thm2 ->
     exists p sg X, v = 'tagged['K1 (qT (Fk p sg) '* X), thm2_nm] /\ holdsP p sg) /\
  (forall v f g, infer PO @ v ==> Sm (r72.E f g) ->
     forall n w, g @ department.numeral n ==> w -> f @ department.numeral n ==> w).
Proof.
  split; [|split].
  - intros v A B N H. destruct (typed_proofB_holds_O PO PO_HO v A B N H) as [x [X [_ [_ [_ U]]]]]. exact U.
  - intros v H. destruct (typed_thm2_holds_O PO PO_HOt v H) as [p [sg [X [E [_ [_ U]]]]]].
    exists p, sg, X. split; [exact E|exact U].
  - intros v f g H. destruct (no_junk PO v _ H) as [c [F [D [-> [Hc [HD HG]]]]]].
    destruct (PO_inv _ _ HD) as [[r [Eq _]]|[[r [Eq ->]]|HL]].
    + exfalso. unfold r72.e_name in Eq. injection Eq as Eq _. discriminate Eq.
    + unfold r72.e_name in Eq. injection Eq as <-.
      destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [gd [Hg HG']].
      pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
      destruct (r72.e_guard_inv _ _ HG') as [X [f' [g' [-> [Er Hs]]]]].
      cbn [dqT] in Er. rewrite !dqT_qT in Er. injection Er as <- <-. rewrite r72.toN_numeral in Hs.
      exact (r4.seF_sound _ _ _ Hs).
    + exfalso. destruct (rows_PO_stem _ _ (lookup_In _ _ _ HL)) as [k Ek].
      unfold r72.e_name in Ek. symmetry in Ek. exact (iter_not_fork _ _ _ Ek).
Qed.

(** ** Examples *)
(** The rules' tagged programs are values of their names. *)
Lemma symB_typed : infer PO @ symB_prf ==> Sm ('label[symB_nm]).
Proof.
  apply (infer_tag PO symcB symB_nm symcB D_symB); [apply concrete_is_self_typed, symcB_concrete|exact PO_sym|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec symcB symcB) as G. destruct (combination_eq_dec symcB symcB); [exact G|contradiction].
Qed.
Lemma trB_typed : infer PO @ trB_prf ==> Sm ('label[trB_nm]).
Proof.
  apply (infer_tag PO trcB trB_nm trcB D_trB); [apply concrete_is_self_typed, trcB_concrete|exact PO_trans|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec trcB trcB) as G. destruct (combination_eq_dec trcB trcB); [exact G|contradiction].
Qed.
Lemma indB_typed : infer PO @ indB_prf ==> Sm ('label[indB_nm]).
Proof.
  apply (infer_tag PO indcB indB_nm indcB D_indB); [apply concrete_is_self_typed, indcB_concrete|exact PO_ind|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec indcB indcB) as G. destruct (combination_eq_dec indcB indcB); [exact G|contradiction].
Qed.
Lemma instB_typed : infer PO @ instB_prf ==> Sm ('label[instB_nm]).
Proof.
  apply (infer_tag PO instcB instB_nm instcB D_instB); [apply concrete_is_self_typed, instcB_concrete|exact PO_inst|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec instcB instcB) as G. destruct (combination_eq_dec instcB instcB); [exact G|contradiction].
Qed.
Lemma andI_typed_PO : infer PO @ andI ==> Sm ('label[andI_nm]).
Proof.
  apply (infer_tag PO andc andI_nm andc D_andI); [apply concrete_is_self_typed, andc_concrete|exact PO_andI|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec andc andc) as G. destruct (combination_eq_dec andc andc); [exact G|contradiction].
Qed.
Lemma mp_typed_PO : infer PO @ mp ==> Sm ('label[mp_nm]).
Proof.
  apply (infer_tag PO mpc mp_nm mpc D_mp); [apply concrete_is_self_typed, mpc_concrete|exact PO_mp|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec mpc mpc) as G. destruct (combination_eq_dec mpc mpc); [exact G|contradiction].
Qed.
Lemma concl_typed_PO : infer PO @ concl ==> Sm ('label[concl_nm]).
Proof.
  apply (infer_tag PO conclc concl_nm conclc D_concl); [apply concrete_is_self_typed, conclc_concrete|exact PO_concl|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec conclc conclc) as G. destruct (combination_eq_dec conclc conclc); [exact G|contradiction].
Qed.
Lemma allT_typed_PO : infer PO @ r85.allT ==> Sm ('label[r85.allT_nm]).
Proof.
  apply (infer_tag PO r85.allc r85.allT_nm r85.allc r85.D_allT);
    [apply concrete_is_self_typed, r85.allc_concrete|exact PO_allT|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec r85.allc r85.allc) as G. destruct (combination_eq_dec r85.allc r85.allc); [exact G|contradiction].
Qed.

(** *** sym: the proof of b && tt = b (r74, r77) gives a proof of b = b && tt. *)
Definition pB_andtt : Combination := 'tagged['K1 (qT s_andtt), pB_name S_andtt].
Definition S_ttand : Combination := Fk (Fk P0 (and2 P0 ttT)) sB.

Lemma pB_andtt_typed : infer PO @ pB_andtt ==> Sm (ProofB S_andtt).
Proof. apply (prfB_typed_O PO PO_pB). exact s_andtt_ok. Qed.

Lemma sym_andtt_eval : symB_prf @ pB_andtt ==>
  'tagged['K1 (Fk (Fk (Sm Lf) (qT s_andtt)) Lf), Fk pB_nm (swn (qT S_andtt))].
Proof. unfold symB_prf, pB_andtt, pB_name. apply tagged_eval, symcB_eval. Qed.

Theorem sym_example_PO : exists w, symB_prf @ pB_andtt ==> w /\ infer PO @ w ==> Sm (ProofB S_ttand).
Proof.
  eexists. split; [exact sym_andtt_eval|].
  eapply (tp_sound PO proof_ontology_sound); [apply symB_typed|apply pB_andtt_typed| |exact sym_andtt_eval].
  unfold S_andtt, S_ttand. apply sym_type_PO.
Qed.

(** *** trans: trans (sym p, p) : ProofB[b = b], for p the proof of b && tt = b. *)
Definition S_bb : Combination := Fk (Fk P0 P0) sB.

Theorem trans_example_PO : exists w1 w,
  symB_prf @ pB_andtt ==> w1 /\ trB_prf @ (w1 '* pB_andtt) ==> w /\ infer PO @ w ==> Sm (ProofB S_bb).
Proof.
  assert (H1 : infer PO @ 'tagged['K1 (Fk (Fk (Sm Lf) (qT s_andtt)) Lf), Fk pB_nm (swn (qT S_andtt))] ==> Sm (ProofB S_ttand)).
  { eapply (tp_sound PO proof_ontology_sound); [apply symB_typed|apply pB_andtt_typed| |exact sym_andtt_eval].
    unfold S_andtt, S_ttand. apply sym_type_PO. }
  assert (Et : trnS (swn (qT S_andtt)) (qT S_andtt) = Some (qT S_bb)) by (vm_compute; reflexivity).
  eexists _, _. split; [exact sym_andtt_eval|]. split.
  - unfold trB_prf, pB_andtt, pB_name. apply tagged_eval, trcB_eval. exact Et.
  - eapply (tp_sound PO proof_ontology_sound); [apply trB_typed|apply pair_typed; [exact H1|apply pB_andtt_typed]| |].
    + unfold S_ttand, S_andtt, S_bb. apply (trans_type_PO P0 (and2 P0 ttT) P0 sB).
    + unfold trB_prf, pB_andtt, pB_name. apply tagged_eval, trcB_eval. exact Et.
Qed.

(** *** ind: the list induction inside the search's certificate for xs ++ [] = xs (r67),
    accepted by chkB as by chkL. *)
Lemma cb_okB : chkB cb = Some Sb. Proof. vm_compute. reflexivity. Qed.
Lemma cs_okB : chkB cs = Some Ss. Proof. vm_compute. reflexivity. Qed.
Definition pB_b : Combination := 'tagged['K1 (qT cb), pB_name Sb].
Definition pB_s : Combination := 'tagged['K1 (qT cs), pB_name Ss].

Theorem ind_example_PO : exists w,
  indB_prf @ (pB_b '* pB_s) ==> w /\ infer PO @ w ==> Sm (ProofB S_ind).
Proof.
  assert (Hi : indBTs Lf = true) by reflexivity.
  pose proof (indSB_hit f_an G_an H_an Lf Lf Hi) as Et.
  assert (E : indB_prf @ (pB_b '* pB_s) ==> 'tagged['K1 (Xind (qT cb) (qT cs) (qT (Fk f_an (Fk G_an (Fk H_an Lf))))),
      Fk pB_nm (qT (Fk (Fk f_an (cpT (lrecT G_an H_an) (Fk P0 Lf))) (Sm (Fk (Sm Lf) Lf))))])
    by (unfold indB_prf, pB_b, pB_s, pB_name; apply tagged_eval, indcB_eval; exact Et).
  eexists. split; [exact E|].
  eapply (tp_sound PO proof_ontology_sound);
    [apply indB_typed|apply pair_typed; apply (prfB_typed_O PO PO_pB); [exact cb_okB|exact cs_okB]| |exact E].
  unfold S_ind, Sb, Ss. replace sL with (Sm (Fk (Sm Lf) Lf)) by reflexivity.
  apply (ind_type_PO f_an G_an H_an Lf Lf Hi).
Qed.

(** *** inst: rev (rev xs) = xs (found by searchB, r74) at xs := nil, at the empty signature. *)
Definition S_revrevB : Combination := Fk (Fk (rev1 (rev1 P0)) P0) sLB.
Definition pB_revrev : Combination := 'tagged['K1 (qT s_revrevB), pB_name S_revrevB].
Definition S_instB : Combination := Fk (Fk (cpT (rev1 (rev1 P0)) T_nil) (cpT P0 T_nil)) M_nil.

Lemma pB_revrev_typed : infer PO @ pB_revrev ==> Sm (ProofB S_revrevB).
Proof. apply (prfB_typed_O PO PO_pB). exact s_revrevB_ok. Qed.

Lemma inst_revrev_eval : instB_prf @ (pB_revrev '* (qT T_nil '* qT M_nil)) ==>
  'tagged['K1 (Xin (qT s_revrevB) (qT T_nil) (qT M_nil)), Fk pB_nm (qT (newS (qT S_revrevB) (qT T_nil) (qT M_nil)))].
Proof. unfold instB_prf, pB_revrev, pB_name. apply tagged_eval, instcB_eval. Qed.

Theorem inst_example_PO : exists w,
  instB_prf @ (pB_revrev '* (qT T_nil '* qT M_nil)) ==> w /\ infer PO @ w ==> Sm (ProofB S_instB).
Proof.
  eexists. split; [exact inst_revrev_eval|].
  eapply (tp_sound PO proof_ontology_sound);
    [apply instB_typed
    |apply pair_typed; [exact pB_revrev_typed|apply pair_typed; apply concrete_is_self_typed, qT_concrete]
    | |exact inst_revrev_eval].
  unfold S_revrevB, S_instB. apply inst_type_PO; vm_compute; reflexivity.
Qed.

(** *** andI, mp and concl on the theorems of r82 and r83 *)
Lemma thm_andtt_PO : infer PO @ thm_andtt ==> Sm Thm2.
Proof. exact (thm2v_typed_O PO PO_thm2 _ _ _ and_tt_sorted s_eqtt_ok). Qed.
Lemma thm_imp_PO : infer PO @ thm_imp ==> Sm Thm2.
Proof. exact (thm2v_typed_O PO PO_thm2 _ _ _ imp_sorted s_imp_ok). Qed.

Theorem andI_example_PO : infer_expression PO @ (andI @ (thm_andtt '* thm_andtt)) ==> Sm Thm2 /\
  andI @ (thm_andtt '* thm_andtt) ==> thm_and_and /\ infer PO @ thm_and_and ==> Sm Thm2.
Proof.
  split; [|split; [exact andI_example_value|]].
  - eapply ie_fork; [apply ie_stem, andI_typed_PO|apply ie_stem, pair_typed; exact thm_andtt_PO|exact andI_type_PO].
  - eapply (tp_sound PO proof_ontology_sound);
      [apply andI_typed_PO|apply pair_typed; exact thm_andtt_PO|exact andI_type_PO|exact andI_example_value].
Qed.

Theorem mp_example_PO : infer_expression PO @ (mp @ (thm_andtt '* thm_imp)) ==> Sm Thm2 /\
  mp @ (thm_andtt '* thm_imp) ==> thm_nn /\ infer PO @ thm_nn ==> Sm Thm2.
Proof.
  split; [|split; [exact mp_example_value|]].
  - eapply ie_fork; [apply ie_stem, mp_typed_PO|apply ie_stem, pair_typed; [exact thm_andtt_PO|exact thm_imp_PO]|exact mp_type_PO].
  - eapply (tp_sound PO proof_ontology_sound);
      [apply mp_typed_PO|apply pair_typed; [exact thm_andtt_PO|exact thm_imp_PO]|exact mp_type_PO|exact mp_example_value].
Qed.

Theorem concl_example_PO : infer_expression PO @ (concl @ thm_andtt) ==> Sm PropT /\
  concl @ thm_andtt ==> propv and_tt_prop sB /\ infer PO @ propv and_tt_prop sB ==> Sm PropT.
Proof.
  split; [|split; [exact concl_and_tt_value|]].
  - eapply ie_fork; [apply ie_stem, concl_typed_PO|apply ie_stem, thm_andtt_PO|apply concl_type_PO].
  - eapply (tp_sound PO proof_ontology_sound);
      [apply concl_typed_PO|exact thm_andtt_PO|exact concl_type_PO|exact concl_and_tt_value].
Qed.

(** *** allT: the proposition "for all x : Nat, x = x + 0" is computed by allT,
    is its own type, decodes to E[I, plus0], and r72's fuel proof inhabits it. *)
Theorem plus0_is_an_E_PO : infer PO @ r72.p_plus0 ==> Sm (r72.E 'I r1.plus0).
Proof.
  unfold r72.p_plus0, r72.fuel3.
  apply (infer_tag PO _ (r72.e_name 'I r1.plus0) ('K1 (Nat.iter 3 Sm Lf)) (r72.D_E (qT (Fk 'I r1.plus0)))).
  - apply concrete_is_self_typed, r72.fuel_concrete.
  - apply PO_E.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    apply (r72.e_guard_hit _ _ 'I r1.plus0); [apply dqT_qT|]. rewrite r72.toN_numeral, r72.cnt_iter.
    exact (runp_sound 3000 _ _ r4.seF_plus0).
Qed.

Theorem allT_example_PO : exists w P,
  r85.allT @ r85.arg0 ==> w /\ infer PO @ w ==> Sm w /\ identifiers.decode_p @ w ==> Sm P /\
  infer PO @ r72.p_plus0 ==> Sm P.
Proof.
  exists (identifiers.code (r72.E 'I r1.plus0)), (r72.E 'I r1.plus0).
  split; [apply r85.allT_eval|]. split.
  - eapply (tp_sound PO proof_ontology_sound);
      [exact allT_typed_PO
      |apply concrete_is_self_typed, r85.arg_concrete, r85.cN_concrete
      |apply allT_type_PO
      |apply r85.allT_eval].
  - split; [apply identifiers.decode_p_code|exact plus0_is_an_E_PO].
Qed.

(** One Print Assumptions on the tuple of the main results. *)
Definition r89_results := (proof_ontology_sound, PO_names_distinct,
  sym_type_PO, trans_type_PO, ind_type_PO, inst_type_PO, andI_type_PO, mp_type_PO, concl_type_PO, allT_type_PO,
  proof_ontology_logically_sound,
  sym_example_PO, trans_example_PO, ind_example_PO, inst_example_PO, andI_example_PO, mp_example_PO,
  concl_example_PO, allT_example_PO).
Print Assumptions r89_results.
