(** * r138 (2026-12-07): total guarded rules returning Option[ThmP] (r137, "option 2").
    rule2P / rule0P (r137) stay partial: a misapplied rule has no value.  Beside them,
        try2P : Sg X '* (ThmP '* ThmP) -> Option[ThmP]
        try0P : Sg X -> Option[ThmP]
    reuse gR2P / gR0P (which compute the verdict R and the candidate theorem) and replace
    gateP by a total test on R: a fork gives some[ThmP, candidate], anything else none[ThmP].
    Option[ThmP] = label[opt_tag (code ThmP)] (src_type42 data_types); code ThmP is the
    concrete Fk (Fk Lf Lf) thmP_nm, and Option at ThmP needs one row, D_opt (code ThmP),
    sound by opt_decl_sound.  none and some are built at run time (tagger_t), since a
    literal tagged value in the carrier would fail sg_ok. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department divergence.
From BigStep Require lists identifiers data_types.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110 r111 r119 r120 r121 r122 r125 r133 r134 r135 r136 r137.
From Reflect Require r89 r91 r102 r132.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation get_s := BigStep.updates.get_s.
Local Notation Option := BigStep.data_types.Option.
Local Notation none := BigStep.data_types.none.
Local Notation some := BigStep.data_types.some.
Local Notation opt_tag := BigStep.data_types.opt_tag.
Local Notation D_opt := BigStep.data_types.D_opt.
Local Notation code := BigStep.identifiers.code.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.

Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged cdither validJQ.
Local Opaque jP mkP.

(** ** Option at ThmP *)
Lemma code_ThmP : code ThmP = Fk (Fk Lf Lf) thmP_nm.
Proof. apply BigStep.identifiers.code_label. vm_compute. reflexivity. Qed.
Definition optTag : Combination := Fk BigStep.data_types.opt_nm (Fk (Fk Lf Lf) thmP_nm).
Lemma optTag_eq : opt_tag (code ThmP) = optTag.
Proof. rewrite code_ThmP. reflexivity. Qed.

Definition declares_OptP (O : Combination) : Prop := O @ opt_tag (code ThmP) @r tp O ==> Sm (D_opt (code ThmP)).

Section OptP.
Variable O : Combination.
Hypothesis HO : declares_OptP O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Theorem noneP_typed : none ThmP : Option ThmP.
Proof.
  eapply infer_tag; [|exact HO|].
  - apply concrete_is_self_typed; reflexivity.
  - eapply BigStep.typing.app2; [apply guard_of_pair|apply BigStep.data_types.og_hit; auto].
Qed.

Theorem someP_typed : forall a, a : ThmP -> some ThmP a : Option ThmP.
Proof.
  intros a Ha. eapply infer_tag; [|exact HO|].
  - apply infer_fork; [reflexivity|apply concrete_is_self_typed; reflexivity| |reflexivity].
    apply infer_fork; [reflexivity|apply infer_leaf|exact Ha|reflexivity].
  - eapply BigStep.typing.app2; [apply guard_of_pair|apply BigStep.data_types.og_hit; auto].
Qed.
End OptP.

(** ** The total test: on R '* x, some[ThmP, x] if R is a fork, else none[ThmP] *)
Definition optV (R x : Combination) : Combination := if isFk R then some ThmP x else none ThmP.

Definition mkSomeP : Combination := Eval cbv -[thmP_nm BigStep.data_types.opt_nm] in to_tree (star "x"
  (BigStep.updates.tagger_t (Val optTag) @@ ''S2[Val 'snd, ''K1 (Ref "x")])).
Lemma mkSomeP_ok : forall x, mkSomeP @ x ==> some ThmP x.
Proof. intros x. unfold BigStep.data_types.some. rewrite optTag_eq. unfold mkSomeP, optTag. run. Qed.
Definition mkNoneP : Combination := Eval cbv -[thmP_nm BigStep.data_types.opt_nm] in to_tree (star "x"
  (BigStep.updates.tagger_t (Val optTag) @@ (Val ('K1 'fst) @@ Ref "x"))).
Lemma mkNoneP_ok : forall x, mkNoneP @ x ==> none ThmP.
Proof. intros x. unfold BigStep.data_types.none. rewrite optTag_eq. unfold mkNoneP, optTag. run. Qed.

Definition isF : Combination := 'triage['KI, 'K1 'KI, 'K1 ('K1 'K)].
Local Opaque mkSomeP mkNoneP.
Definition tryG : Combination := Eval cbv -[mkSomeP mkNoneP] in to_tree (star "a"
  (Val isF @@ (Val 'fst @@ Ref "a") @@ (Val mkSomeP @@ (Val 'snd @@ Ref "a")) @@ (Val mkNoneP @@ Ref "a"))).

Lemma tryG_ok : forall R x, tryG @ (R '* x) ==> optV R x.
Proof.
  intros R x. unfold optV.
  pose proof (fst_pair R x) as F1. pose proof (snd_pair R x) as F2.
  pose proof (mkSomeP_ok x) as S. pose proof (mkNoneP_ok (R '* x)) as N.
  destruct R as [|u|a b]; cbn [isFk]; unfold tryG, isF in *; run.
Qed.

(** ** The carriers: gR2P / gR0P (r137) followed by the total test *)
Definition try2PC : Combination := comp tryG gR2P.
Lemma try2PC_ok : sg_ok try2PC = true. Proof. vm_compute. reflexivity. Qed.
Lemma try2PC_eval : forall X J1 c1 J2 c2,
  try2PC @ (sg X '* (thmP_of J1 c1 '* thmP_of J2 c2)) ==> optV (rv X J1 J2) (thmP_of (rv X J1 J2) (node X c1 c2)).
Proof. intros. unfold try2PC. apply comp_iff. eexists; split; [apply gR2P_eval|apply tryG_ok]. Qed.

Definition try0PC : Combination := comp tryG gR0P.
Lemma try0PC_ok : sg_ok try0PC = true. Proof. vm_compute. reflexivity. Qed.
Lemma try0PC_eval : forall X,
  try0PC @ sg X ==> optV (chkS4 (node X Lf Lf)) (thmP_of (chkS4 (node X Lf Lf)) (node X Lf Lf)).
Proof. intros. unfold try0PC. apply comp_iff. eexists; split; [apply gR0P_eval|apply tryG_ok]. Qed.

(** ** Elimination programs: as ruleE2P / ruleE0P, result Option ThmP *)
Definition tryE2P : Combination := Eval cbv -[equal get_r get_l get_s sg_nm] in
  to_tree (star "n" (star "a" (star "U"
    ((star "x" (Val equal @@ Ref "U" @@ (BigStep.updates.lab (fk (Val sg_nm) (Ref "x")) ''* Val (ThmP '* ThmP))
        @@ Val (Sm (Option ThmP)) @@ Val Lf))
     @@ XU1)))).
Definition tryEV2P (U : Combination) : Combination :=
  if combination_eq_dec U (Sg (R3c (PU1 U)) '* (ThmP '* ThmP)) then Sm (Option ThmP) else Lf.
Lemma tryE2P_ok : forall m a U, tryE2P @ m @r a @r U ==> tryEV2P U.
Proof.
  intros m a U. unfold tryEV2P, PU1, R3c, Sg.
  set (P0 := match Lo U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (Lo U)) as A2.
  assert (A2b : get_s @ Lo U ==> P0) by (unfold P0; destruct (Lo U); exact A2). clear A2.
  pose proof (get_r_spec P0) as A3. pose proof (get_r_spec (Ro P0)) as A4.
  pose proof (get_r_spec (Ro (Ro P0))) as A5. pose proof (get_r_spec (Ro (Ro (Ro P0)))) as A6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro P0))))) as A7.
  set (x := Ro (Ro (Ro (Ro (Ro P0))))) in *.
  pose proof (equal_bt U ('label[Fk sg_nm x] '* (ThmP '* ThmP))) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold tryE2P, XU1, R3 in *; run.
Qed.

Definition tryE0P : Combination := Eval cbv -[equal get_r sg_nm] in
  to_tree (star "n" (star "a" (star "U"
    (Val equal @@ Ref "U" @@ BigStep.updates.lab (fk (Val sg_nm) (R3 (Ref "U"))) @@ Val (Sm (Option ThmP)) @@ Val Lf)))).
Definition tryEV0P (U : Combination) : Combination := if combination_eq_dec U (Sg (R3c U)) then Sm (Option ThmP) else Lf.
Lemma tryE0P_ok : forall m a U, tryE0P @ m @r a @r U ==> tryEV0P U.
Proof.
  intros m a U. unfold tryEV0P, R3c, Sg.
  pose proof (get_r_spec U) as A1. pose proof (get_r_spec (Ro U)) as A2. pose proof (get_r_spec (Ro (Ro U))) as A3.
  pose proof (equal_bt U ('label[Fk sg_nm (Ro (Ro (Ro U)))])) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold tryE0P, R3 in *; run.
Qed.

Definition try2P_nm : Combination := Nat.iter 142 Sm Lf.
Definition try0P_nm : Combination := Nat.iter 143 Sm Lf.
Definition D_try2P : Combination := guard1 (sty try2PC) '* tryE2P.
Definition D_try0P : Combination := guard1 (sty try0PC) '* tryE0P.
Definition try2P : Combination := 'tagged[try2PC, try2P_nm].
Definition try0P : Combination := 'tagged[try0PC, try0P_nm].

Theorem try2P_eval_some : forall X J1 c1 J2 c2, isFk (rv X J1 J2) = true ->
  try2P @ (sg X '* (thmP_of J1 c1 '* thmP_of J2 c2)) ==> some ThmP (thmP_of (rv X J1 J2) (node X c1 c2)).
Proof.
  intros X J1 c1 J2 c2 Hf. unfold try2P. apply tagged_eval.
  pose proof (try2PC_eval X J1 c1 J2 c2) as E. unfold optV in E. rewrite Hf in E. exact E.
Qed.
Theorem try2P_eval_none : forall X J1 c1 J2 c2, isFk (rv X J1 J2) = false ->
  try2P @ (sg X '* (thmP_of J1 c1 '* thmP_of J2 c2)) ==> none ThmP.
Proof.
  intros X J1 c1 J2 c2 Hf. unfold try2P. apply tagged_eval.
  pose proof (try2PC_eval X J1 c1 J2 c2) as E. unfold optV in E. rewrite Hf in E. exact E.
Qed.
Theorem try0P_eval_some : forall X, isFk (chkS4 (node X Lf Lf)) = true ->
  try0P @ sg X ==> some ThmP (thmP_of (chkS4 (node X Lf Lf)) (node X Lf Lf)).
Proof.
  intros X Hf. unfold try0P. apply tagged_eval.
  pose proof (try0PC_eval X) as E. unfold optV in E. rewrite Hf in E. exact E.
Qed.
Theorem try0P_eval_none : forall X, isFk (chkS4 (node X Lf Lf)) = false -> try0P @ sg X ==> none ThmP.
Proof.
  intros X Hf. unfold try0P. apply tagged_eval.
  pose proof (try0PC_eval X) as E. unfold optV in E. rewrite Hf in E. exact E.
Qed.

(** ** Soundness and typing at any O declaring ThmP, Sg, Prop and Option ThmP *)
Section TSound.
Variable O : Combination.
Hypothesis HT : declares_ThmP O.
Hypothesis HS : declares_Sg O.
Hypothesis HP : declares_Prop O.
Hypothesis HO : declares_OptP O.

Theorem try2P_decl_sound : decl_sound O try2P_nm D_try2P.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC try2PC_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (tryE2P_ok _ _ U)) as EU.
  unfold tryEV2P in EU. destruct (combination_eq_dec U _) as [EU'|]; [|discriminate]. injection EU as EV. subst V.
  rewrite EU' in Hv. clear EU'.
  destruct (pair_type_inv O v _ _ Hv) as [x [v12 [-> [Hx H12]]]].
  apply (sg_value O HS) in Hx. subst x.
  destruct (pair_type_inv O v12 _ _ H12) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (ThmP_holds_O O HT HS HP v1 Hv1) as [J1 [c1 [-> [_ [H1 _]]]]].
  destruct (ThmP_holds_O O HT HS HP v2 Hv2) as [J2 [c2 [-> [_ [H2 _]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (try2PC_eval _ _ _ _ _)) as ->.
  unfold optV. destruct (isFk (rv (R3c (PU1 U)) J1 J2)) eqn:Hf; [|exact (noneP_typed O HO)].
  apply (someP_typed O HO).
  assert (E : chkS4 (node (R3c (PU1 U)) c1 c2) = rv (R3c (PU1 U)) J1 J2) by (rewrite chkS4_node, H1, H2; reflexivity).
  apply (ThmP_intro_O O HT HS); [exact E|].
  destruct (chkR4_sound _ _ (chkS4_chkR4 (node (R3c (PU1 U)) c1 c2))) as [E0|[_ V]];
    [rewrite E in E0; rewrite E0 in Hf; discriminate Hf|rewrite <- E; exact V].
Qed.

Theorem try0P_decl_sound : decl_sound O try0P_nm D_try0P.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC try0PC_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (tryE0P_ok _ _ U)) as EU.
  unfold tryEV0P in EU. destruct (combination_eq_dec U _) as [EU'|]; [|discriminate]. injection EU as EV. subst V.
  rewrite EU' in Hv. apply (sg_value O HS) in Hv. subst v.
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (try0PC_eval _)) as ->.
  unfold optV. destruct (isFk (chkS4 (node (R3c U) Lf Lf))) eqn:Hf; [|exact (noneP_typed O HO)].
  apply (someP_typed O HO).
  apply (ThmP_intro_O O HT HS); [reflexivity|].
  destruct (chkR4_sound _ _ (chkS4_chkR4 (node (R3c U) Lf Lf))) as [E0|[_ V]];
    [rewrite E0 in Hf; discriminate Hf|exact V].
Qed.

Hypothesis HY2 : O @ try2P_nm @r tp O ==> Sm D_try2P.
Hypothesis HY0 : O @ try0P_nm @r tp O ==> Sm D_try0P.

Theorem try2P_typed : infer O @ try2P ==> Sm ('label[try2P_nm]).
Proof. exact (genRF_typed O HS try2PC tryE2P try2P_nm try2PC_ok HY2). Qed.
Theorem try0P_typed : infer O @ try0P ==> Sm ('label[try0P_nm]).
Proof. exact (genRF_typed O HS try0PC tryE0P try0P_nm try0PC_ok HY0). Qed.

Theorem try2P_type : forall X, tp O @ 'label[try2P_nm] @r (Sg X '* (ThmP '* ThmP)) ==> Sm (Option ThmP).
Proof.
  intros X. eapply tp_abs; [exact HY2|]. apply elim_of_fwd.
  pose proof (tryE2P_ok try2P_nm (tp O) (Sg X '* (ThmP '* ThmP))) as E. unfold tryEV2P in E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction n; reflexivity].
Qed.
Theorem try0P_type : forall X, tp O @ 'label[try0P_nm] @r Sg X ==> Sm (Option ThmP).
Proof.
  intros X. eapply tp_abs; [exact HY0|]. apply elim_of_fwd.
  pose proof (tryE0P_ok try0P_nm (tp O) (Sg X)) as E. unfold tryEV0P in E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction n; reflexivity].
Qed.

(** applications as expressions *)
Definition tryApp2 (X e1 e2 : Combination) : Combination := Fk (Sm try2P) (pairE (Sm (sg X)) (pairE e1 e2)).
Definition tryApp0 (X : Combination) : Combination := Fk (Sm try0P) (Sm (sg X)).

Theorem tryApp2_typed : forall X e1 e2, infer_expression O @ e1 ==> Sm ThmP -> infer_expression O @ e2 ==> Sm ThmP ->
  infer_expression O @ tryApp2 X e1 e2 ==> Sm (Option ThmP).
Proof.
  intros X e1 e2 T1 T2. eapply ie_fork; [apply ie_stem, try2P_typed| |apply try2P_type].
  apply pairE_typed; [apply ie_stem, sg_typed_one, HS|apply pairE_typed; assumption].
Qed.
Theorem tryApp0_typed : forall X, infer_expression O @ tryApp0 X ==> Sm (Option ThmP).
Proof. intros X. eapply ie_fork; [apply ie_stem, try0P_typed|apply ie_stem, sg_typed_one, HS|apply try0P_type]. Qed.
End TSound.

Lemma tryApp2_eval : forall X e1 e2 v1 v2 w, e1 ==> v1 -> e2 ==> v2 ->
  try2P @ (sg X '* (v1 '* v2)) ==> w -> tryApp2 X e1 e2 ==> w.
Proof.
  intros X e1 e2 v1 v2 w E1 E2 H.
  eapply eval_pair; [apply eval_val|apply pairE_eval; [apply eval_val|apply pairE_eval; [exact E1|exact E2]]|exact H].
Qed.
Lemma tryApp0_eval : forall X w, try0P @ sg X ==> w -> tryApp0 X ==> w.
Proof. intros X w H. apply eval_arg_value with (v2 := sg X); [apply eval_val|exact H]. Qed.

(** ** The ontology O_R8: O_R7's rows, Option ThmP, try2P, try0P *)
Definition rows_R8 : list (Combination * Combination) :=
  [(thmP_nm, D_ThmP); (rule2P_nm, D_rule2P); (rule0P_nm, D_rule0P); (prop_nm, D_Prop); (conclP_nm, D_conclP);
   (opt_tag (code ThmP), D_opt (code ThmP)); (try2P_nm, D_try2P); (try0P_nm, D_try0P)].
Definition O_R8 : Combination := alt sg_entry (rows rows_R8).

Lemma rows_R8_partial : forall n, exists p, rows rows_R8 @ n ==> p.
Proof. intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_R8 n Lf)) as [p [Hp _]]. eexists; exact Hp. Qed.

Lemma O_R8_inv : forall n a D, O_R8 @ n @r a ==> Sm D ->
  (exists x, n = Fk sg_nm x /\ D = D_Sg) \/ lookup rows_R8 n = Some D.
Proof.
  intros n a D H. unfold O_R8 in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - injection E as <-. left. exact (sg_entry_inv _ _ _ H1).
  - right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_R8 n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Local Ltac row8 n := unfold O_R8; apply alt_none; [apply sg_entry_miss; reflexivity|exact (rows_spec rows_R8 n (tp O_R8))].
Lemma O_R8_rowT : declares_ThmP O_R8. Proof. unfold declares_ThmP. row8 thmP_nm. Qed.
Lemma O_R8_row2 : O_R8 @ rule2P_nm @r tp O_R8 ==> Sm D_rule2P. Proof. row8 rule2P_nm. Qed.
Lemma O_R8_row0 : O_R8 @ rule0P_nm @r tp O_R8 ==> Sm D_rule0P. Proof. row8 rule0P_nm. Qed.
Lemma O_R8_rowP : declares_Prop O_R8. Proof. unfold declares_Prop. row8 prop_nm. Qed.
Lemma O_R8_rowC : O_R8 @ conclP_nm @r tp O_R8 ==> Sm D_conclP. Proof. row8 conclP_nm. Qed.
Lemma O_R8_rowO : declares_OptP O_R8. Proof. unfold declares_OptP. row8 (opt_tag (code ThmP)). Qed.
Lemma O_R8_rowY2 : O_R8 @ try2P_nm @r tp O_R8 ==> Sm D_try2P. Proof. row8 try2P_nm. Qed.
Lemma O_R8_rowY0 : O_R8 @ try0P_nm @r tp O_R8 ==> Sm D_try0P. Proof. row8 try0P_nm. Qed.

Lemma O_R8_Sg : declares_Sg O_R8.
Proof.
  intros x D. split.
  - intros H. destruct (O_R8_inv _ _ _ H) as [[x' [_ ->]]|E]; [reflexivity|discriminate E].
  - intros ->. unfold O_R8. apply alt_some; [apply sg_entry_hit|apply rows_R8_partial].
Qed.

Theorem O_R8_declares : declares_ThmP O_R8 /\ declares_Sg O_R8 /\ declares_Prop O_R8 /\ declares_OptP O_R8.
Proof. exact (conj O_R8_rowT (conj O_R8_Sg (conj O_R8_rowP O_R8_rowO))). Qed.

Theorem O_R8_sound : ontology_sound O_R8.
Proof.
  destruct O_R8_declares as [HT [HS [HP HO]]].
  intros n D H. destruct (O_R8_inv _ _ _ H) as [[x [-> ->]]|HL]; [apply sg_decl_sound|].
  apply r89.lookup_In in HL. unfold rows_R8 in HL. cbn [In] in HL.
  destruct HL as [HL|[HL|[HL|[HL|[HL|[HL|[HL|[HL|[]]]]]]]]]; injection HL as <- <-;
    [apply thmP_decl_sound|exact (rule2P_decl_sound O_R8 HT HS HP)|exact (rule0P_decl_sound O_R8 HT HS)
    |apply prop_decl_sound|exact (conclP_decl_sound O_R8 HT HS HP)|apply BigStep.data_types.opt_decl_sound
    |exact (try2P_decl_sound O_R8 HT HS HP HO)|exact (try0P_decl_sound O_R8 HT HS HO)].
Qed.

(** ** Examples: transitivity tried on x = x + 0 and plus0 = plus0 (fits), and on x = x + 0 twice
    (the middle programs x + 0 and x differ: none); reflexivity tried with no premises (fits),
    transitivity tried with no premises (none). *)
Definition J_x0P : Combination := EqJ sN 'I r102.plus0N.
Definition J_rfP : Combination := EqJ sN r102.plus0N r102.plus0N.
Definition X_tr : Combination := Fk (tg 2) (tup [sN; 'I; r102.plus0N; r102.plus0N]).
Definition X_rf : Combination := Fk (tg 0) (tup [sN; r102.plus0N]).
Lemma node_rf : node X_rf Lf Lf = c_rf. Proof. reflexivity. Qed.
Lemma rv_tr_fits : rv X_tr J_x0P J_rfP = J_x0P. Proof. vm_compute. reflexivity. Qed.
Lemma rv_tr_mismatch : rv X_tr J_x0P J_x0P = Lf. Proof. vm_compute. reflexivity. Qed.
Lemma chk_tr0 : chkS4 (node X_tr Lf Lf) = Lf. Proof. vm_compute. reflexivity. Qed.

Definition reflP : Combination := app0P X_rf.
Definition try_trans_ok : Combination := tryApp2 X_tr x0P reflP.
Definition try_trans_bad : Combination := tryApp2 X_tr x0P x0P.

Lemma x0P_good8 : goodP O_R8 r102.cert_x0' x0P.
Proof.
  destruct O_R8_declares as [HT [HS [HP HO]]].
  apply (replayP_ok O_R8 HS O_R8_row2 O_R8_row0 (fun _ => None) ltac:(discriminate)).
  rewrite cert_x0_check4. reflexivity.
Qed.
Lemma reflP_good8 : goodP O_R8 c_rf reflP.
Proof.
  destruct O_R8_declares as [HT [HS [HP HO]]]. rewrite <- node_rf.
  apply (app0P_good O_R8 HS O_R8_row0). rewrite node_rf, c_rf_check. reflexivity.
Qed.

Theorem try_trans_some :
  infer_expression O_R8 @ try_trans_ok ==> Sm (Option ThmP) /\
  exists c, try_trans_ok ==> some ThmP (thmP_of J_x0P c) /\ chkS4 c = J_x0P.
Proof.
  destruct O_R8_declares as [HT [HS [HP HO]]].
  destruct x0P_good8 as [c1 [E1 [K1 T1]]]. destruct reflP_good8 as [c2 [E2 [K2 T2]]].
  rewrite cert_x0_check4 in E1, K1. rewrite c_rf_check in E2, K2.
  split; [exact (tryApp2_typed O_R8 HS O_R8_rowY2 _ _ _ T1 T2)|].
  exists (node X_tr c1 c2). split.
  - eapply tryApp2_eval; [exact E1|exact E2|]. rewrite <- rv_tr_fits at 1.
    apply try2P_eval_some. rewrite rv_tr_fits. reflexivity.
  - rewrite chkS4_node, K1, K2. exact rv_tr_fits.
Qed.

Theorem try_trans_none :
  infer_expression O_R8 @ try_trans_bad ==> Sm (Option ThmP) /\ try_trans_bad ==> none ThmP.
Proof.
  destruct O_R8_declares as [HT [HS [HP HO]]].
  destruct x0P_good8 as [c1 [E1 [K1 T1]]]. rewrite cert_x0_check4 in E1.
  split; [exact (tryApp2_typed O_R8 HS O_R8_rowY2 _ _ _ T1 T1)|].
  eapply tryApp2_eval; [exact E1|exact E1|]. apply try2P_eval_none. exact (f_equal isFk rv_tr_mismatch).
Qed.

Theorem try_refl_some : infer_expression O_R8 @ tryApp0 X_rf ==> Sm (Option ThmP) /\
  tryApp0 X_rf ==> some ThmP (thmP_of J_rfP c_rf).
Proof.
  destruct O_R8_declares as [HT [HS [HP HO]]].
  split; [exact (tryApp0_typed O_R8 HS O_R8_rowY0 X_rf)|].
  apply tryApp0_eval.
  replace (thmP_of J_rfP c_rf) with (thmP_of (chkS4 (node X_rf Lf Lf)) (node X_rf Lf Lf))
    by (rewrite node_rf, c_rf_check; reflexivity).
  apply try0P_eval_some.
  rewrite node_rf, c_rf_check. reflexivity.
Qed.

Theorem try_trans0_none : infer_expression O_R8 @ tryApp0 X_tr ==> Sm (Option ThmP) /\
  tryApp0 X_tr ==> none ThmP.
Proof.
  destruct O_R8_declares as [HT [HS [HP HO]]].
  split; [exact (tryApp0_typed O_R8 HS O_R8_rowY0 X_tr)|].
  apply tryApp0_eval, try0P_eval_none. rewrite chk_tr0. reflexivity.
Qed.

From Stdlib Require Import NArith.
Eval vm_compute in (r99.nsize try2PC, r99.nsize rule2PC, r99.nsize try0PC, r99.nsize rule0PC,
  r99.nsize tryG, r99.nsize gateP, r99.nsize mkSomeP, r99.nsize mkNoneP, r99.nsize tryE2P, r99.nsize ruleE2P,
  r99.nsize tryE0P, r99.nsize ruleE0P).

Definition r138_results := (noneP_typed, someP_typed, tryG_ok,
  (try2P_eval_some, try2P_eval_none, try0P_eval_some, try0P_eval_none),
  (try2P_decl_sound, try0P_decl_sound, try2P_typed, try0P_typed, try2P_type, try0P_type),
  (O_R8_declares, O_R8_sound),
  (try_trans_some, try_trans_none, try_refl_some, try_trans0_none)).
Print Assumptions r138_results.
