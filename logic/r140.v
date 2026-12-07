(** * r140 (2026-12-07): port of r137's commutativity and r138's try rules onto r139's ThmC.
    No new design.
    1. Replay with lemmas (r137 replayP lem) as replayCL; commC = m + n = n + m built from the two
       lemmas x = x + 0 and m + succ n = succ (m + n), given as guard-checked literal theorems
       (r137 lemABP); commC_built, conclC_comm.
    2. try2C : Sg X '* (ThmC '* ThmC) -> Option[ThmC],  try0C : Sg X -> Option[ThmC]:
       carriers comp tryGC gR2C / comp tryGC gR0C (r139 readers), tryGC as r138 tryG at ThmC;
       some/none built at run time by tagger_t.  Option[ThmC] needs one row
       (opt_tag (code ThmC), D_opt (code ThmC)), code ThmC = Fk (Fk Lf Lf) thmC_nm.
    3. O_R10 = O_R9 rows + Option ThmC, try2C (Sm^149), try0C (Sm^150). *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department divergence.
From BigStep Require lists identifiers data_types.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110 r111 r119 r120 r121 r122 r125 r133 r134 r135 r136 r137 r138 r139.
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

Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged cdither validJQ
  BigStep.identifiers.code_p BigStep.identifiers.decode_p.
Local Opaque jC mkC.

(** ** 1. Replay with lemmas (r137 replayP), at ThmC *)
Fixpoint replayCL (lem : Combination -> option Combination) (c : Combination) : Combination :=
  match lem c with Some e => e | None =>
  match c with
  | Fk (Sm t) (Fk P (Fk c1 c2)) =>
      match isFk (chkS4 c1), isFk (chkS4 c2) with
      | true, true => app2C (Fk t P) (replayCL lem c1) (replayCL lem c2)
      | true, false => app2C (Fk t P) (replayCL lem c1) dummyC
      | false, true => app2C (Fk t P) dummyC (replayCL lem c2)
      | false, false => app0C (Fk t P)
      end
  | _ => Lf
  end end.

Section ReplayCL.
Variable O : Combination.
Hypothesis HS : declares_Sg O.
Hypothesis H2 : O @ rule2C_nm @r tp O ==> Sm D_rule2C.
Hypothesis H0 : O @ rule0C_nm @r tp O ==> Sm D_rule0C.

Local Ltac bad H := unfold chkS4, chkH in H; cbn [chkHt] in H; discriminate H.
Theorem replayCL_ok : forall lem, (forall c e, lem c = Some e -> isFk (chkS4 c) = true -> goodC O c e) ->
  forall c, isFk (chkS4 c) = true -> goodC O c (replayCL lem c).
Proof.
  intros lem HL.
  assert (DG : goodC O (node dX Lf Lf) dummyC) by (apply (app0C_good O HS H0); vm_compute; reflexivity).
  fix IH 1. intros c Hf.
  destruct (lem c) as [e|] eqn:EL.
  { replace (replayCL lem c) with e by (destruct c; cbn [replayCL]; rewrite EL; reflexivity). exact (HL c e EL Hf). }
  destruct c as [|u|h d]; [bad Hf|bad Hf|].
  destruct h as [|t|hx hy];
    [unfold chkS4, chkH in Hf; cbn [chkHt] in Hf; rewrite nthP_Lf in Hf; discriminate Hf| |bad Hf].
  destruct d as [|u|P cs]; [bad Hf|bad Hf|].
  destruct cs as [|u|c1 c2]; [bad Hf|bad Hf|].
  cbn [replayCL]. rewrite EL.
  pose proof (chkS4_node (Fk t P) c1 c2) as Ec. unfold node in Ec. cbn [Lo Ro] in Ec. rewrite Ec in Hf.
  destruct (chkS4_dich c1) as [L1|F1]; destruct (chkS4_dich c2) as [L2|F2].
  - rewrite L1, L2 in *. cbn [isFk].
    assert (E0 : chkS4 (Fk (Sm t) (Fk P (Fk c1 c2))) = chkS4 (node (Fk t P) Lf Lf))
      by (rewrite Ec, chkS4_node; reflexivity).
    unfold goodC. rewrite E0. apply (app0C_good O HS H0). rewrite <- E0, Ec. exact Hf.
  - rewrite L1, F2 in *. cbn [isFk].
    apply (app2C_good O HS H2 t P _ _ _ _ c2 DG (IH c2 F2)); [|rewrite Ec; exact Hf].
    rewrite Ec. apply rv_anyL. exact Hf.
  - rewrite F1, L2 in *. cbn [isFk].
    apply (app2C_good O HS H2 t P _ _ _ c1 _ (IH c1 F1) DG); [|rewrite Ec; exact Hf].
    rewrite Ec. apply rv_anyR. exact Hf.
  - rewrite F1, F2. apply (app2C_good O HS H2 t P _ _ _ c1 c2 (IH c1 F1) (IH c2 F2)); [|rewrite Ec; exact Hf].
    rewrite Ec. reflexivity.
Qed.
End ReplayCL.

(** ** 2. Option at ThmC *)
Lemma code_ThmC : code ThmC = Fk (Fk Lf Lf) thmC_nm.
Proof. apply BigStep.identifiers.code_label. vm_compute. reflexivity. Qed.
Definition optTagC : Combination := Fk BigStep.data_types.opt_nm (Fk (Fk Lf Lf) thmC_nm).
Lemma optTagC_eq : opt_tag (code ThmC) = optTagC.
Proof. rewrite code_ThmC. reflexivity. Qed.

Definition declares_OptC (O : Combination) : Prop := O @ opt_tag (code ThmC) @r tp O ==> Sm (D_opt (code ThmC)).

Section OptC.
Variable O : Combination.
Hypothesis HO : declares_OptC O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Theorem noneC_typed : none ThmC : Option ThmC.
Proof.
  eapply infer_tag; [|exact HO|].
  - apply concrete_is_self_typed; reflexivity.
  - eapply BigStep.typing.app2; [apply guard_of_pair|apply BigStep.data_types.og_hit; auto].
Qed.

Theorem someC_typed : forall a, a : ThmC -> some ThmC a : Option ThmC.
Proof.
  intros a Ha. eapply infer_tag; [|exact HO|].
  - apply infer_fork; [reflexivity|apply concrete_is_self_typed; reflexivity| |reflexivity].
    apply infer_fork; [reflexivity|apply infer_leaf|exact Ha|reflexivity].
  - eapply BigStep.typing.app2; [apply guard_of_pair|apply BigStep.data_types.og_hit; auto].
Qed.
End OptC.

(** ** The total test at ThmC: on R '* x, some[ThmC, x] if R is a fork, else none[ThmC] *)
Definition optVC (R x : Combination) : Combination := if isFk R then some ThmC x else none ThmC.

Definition mkSomeC : Combination := Eval cbv -[thmC_nm BigStep.data_types.opt_nm] in to_tree (star "x"
  (BigStep.updates.tagger_t (Val optTagC) @@ ''S2[Val 'snd, ''K1 (Ref "x")])).
Lemma mkSomeC_ok : forall x, mkSomeC @ x ==> some ThmC x.
Proof. intros x. unfold BigStep.data_types.some. rewrite optTagC_eq. unfold mkSomeC, optTagC. run. Qed.
Definition mkNoneC : Combination := Eval cbv -[thmC_nm BigStep.data_types.opt_nm] in to_tree (star "x"
  (BigStep.updates.tagger_t (Val optTagC) @@ (Val ('K1 'fst) @@ Ref "x"))).
Lemma mkNoneC_ok : forall x, mkNoneC @ x ==> none ThmC.
Proof. intros x. unfold BigStep.data_types.none. rewrite optTagC_eq. unfold mkNoneC, optTagC. run. Qed.

Local Opaque mkSomeC mkNoneC.
Definition tryGC : Combination := Eval cbv -[mkSomeC mkNoneC] in to_tree (star "a"
  (Val isF @@ (Val 'fst @@ Ref "a") @@ (Val mkSomeC @@ (Val 'snd @@ Ref "a")) @@ (Val mkNoneC @@ Ref "a"))).

Lemma tryGC_ok : forall R x, tryGC @ (R '* x) ==> optVC R x.
Proof.
  intros R x. unfold optVC.
  pose proof (fst_pair R x) as F1. pose proof (snd_pair R x) as F2.
  pose proof (mkSomeC_ok x) as S. pose proof (mkNoneC_ok (R '* x)) as N.
  destruct R as [|u|a b]; cbn [isFk]; unfold tryGC, isF in *; run.
Qed.

(** ** The carriers: gR2C / gR0C (r139) followed by the total test *)
Definition try2CC : Combination := comp tryGC gR2C.
Lemma try2CC_ok : sg_ok try2CC = true. Proof. vm_compute. reflexivity. Qed.
Lemma try2CC_eval : forall X J1 c1 J2 c2,
  try2CC @ (sg X '* (thmC_of J1 c1 '* thmC_of J2 c2)) ==> optVC (rv X J1 J2) (thmC_of (rv X J1 J2) (node X c1 c2)).
Proof. intros. unfold try2CC. apply comp_iff. eexists; split; [apply gR2C_eval|apply tryGC_ok]. Qed.

Definition try0CC : Combination := comp tryGC gR0C.
Lemma try0CC_ok : sg_ok try0CC = true. Proof. vm_compute. reflexivity. Qed.
Lemma try0CC_eval : forall X,
  try0CC @ sg X ==> optVC (chkS4 (node X Lf Lf)) (thmC_of (chkS4 (node X Lf Lf)) (node X Lf Lf)).
Proof. intros. unfold try0CC. apply comp_iff. eexists; split; [apply gR0C_eval|apply tryGC_ok]. Qed.

(** ** Elimination programs: as ruleE2C / ruleE0C, result Option ThmC *)
Definition tryE2C : Combination := Eval cbv -[equal get_r get_l get_s sg_nm] in
  to_tree (star "n" (star "a" (star "U"
    ((star "x" (Val equal @@ Ref "U" @@ (BigStep.updates.lab (fk (Val sg_nm) (Ref "x")) ''* Val (ThmC '* ThmC))
        @@ Val (Sm (Option ThmC)) @@ Val Lf))
     @@ XU1)))).
Definition tryEV2C (U : Combination) : Combination :=
  if combination_eq_dec U (Sg (R3c (PU1 U)) '* (ThmC '* ThmC)) then Sm (Option ThmC) else Lf.
Lemma tryE2C_ok : forall m a U, tryE2C @ m @r a @r U ==> tryEV2C U.
Proof.
  intros m a U. unfold tryEV2C, PU1, R3c, Sg.
  set (P0 := match Lo U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (Lo U)) as A2.
  assert (A2b : get_s @ Lo U ==> P0) by (unfold P0; destruct (Lo U); exact A2). clear A2.
  pose proof (get_r_spec P0) as A3. pose proof (get_r_spec (Ro P0)) as A4.
  pose proof (get_r_spec (Ro (Ro P0))) as A5. pose proof (get_r_spec (Ro (Ro (Ro P0)))) as A6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro P0))))) as A7.
  set (x := Ro (Ro (Ro (Ro (Ro P0))))) in *.
  pose proof (equal_bt U ('label[Fk sg_nm x] '* (ThmC '* ThmC))) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold tryE2C, XU1, R3 in *; run.
Qed.

Definition tryE0C : Combination := Eval cbv -[equal get_r sg_nm] in
  to_tree (star "n" (star "a" (star "U"
    (Val equal @@ Ref "U" @@ BigStep.updates.lab (fk (Val sg_nm) (R3 (Ref "U"))) @@ Val (Sm (Option ThmC)) @@ Val Lf)))).
Definition tryEV0C (U : Combination) : Combination := if combination_eq_dec U (Sg (R3c U)) then Sm (Option ThmC) else Lf.
Lemma tryE0C_ok : forall m a U, tryE0C @ m @r a @r U ==> tryEV0C U.
Proof.
  intros m a U. unfold tryEV0C, R3c, Sg.
  pose proof (get_r_spec U) as A1. pose proof (get_r_spec (Ro U)) as A2. pose proof (get_r_spec (Ro (Ro U))) as A3.
  pose proof (equal_bt U ('label[Fk sg_nm (Ro (Ro (Ro U)))])) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold tryE0C, R3 in *; run.
Qed.

Definition try2C_nm : Combination := Nat.iter 149 Sm Lf.
Definition try0C_nm : Combination := Nat.iter 150 Sm Lf.
Definition D_try2C : Combination := guard1 (sty try2CC) '* tryE2C.
Definition D_try0C : Combination := guard1 (sty try0CC) '* tryE0C.
Definition try2C : Combination := 'tagged[try2CC, try2C_nm].
Definition try0C : Combination := 'tagged[try0CC, try0C_nm].

Theorem try2C_eval_some : forall X J1 c1 J2 c2, isFk (rv X J1 J2) = true ->
  try2C @ (sg X '* (thmC_of J1 c1 '* thmC_of J2 c2)) ==> some ThmC (thmC_of (rv X J1 J2) (node X c1 c2)).
Proof.
  intros X J1 c1 J2 c2 Hf. unfold try2C. apply tagged_eval.
  pose proof (try2CC_eval X J1 c1 J2 c2) as E. unfold optVC in E. rewrite Hf in E. exact E.
Qed.
Theorem try2C_eval_none : forall X J1 c1 J2 c2, isFk (rv X J1 J2) = false ->
  try2C @ (sg X '* (thmC_of J1 c1 '* thmC_of J2 c2)) ==> none ThmC.
Proof.
  intros X J1 c1 J2 c2 Hf. unfold try2C. apply tagged_eval.
  pose proof (try2CC_eval X J1 c1 J2 c2) as E. unfold optVC in E. rewrite Hf in E. exact E.
Qed.
Theorem try0C_eval_some : forall X, isFk (chkS4 (node X Lf Lf)) = true ->
  try0C @ sg X ==> some ThmC (thmC_of (chkS4 (node X Lf Lf)) (node X Lf Lf)).
Proof.
  intros X Hf. unfold try0C. apply tagged_eval.
  pose proof (try0CC_eval X) as E. unfold optVC in E. rewrite Hf in E. exact E.
Qed.
Theorem try0C_eval_none : forall X, isFk (chkS4 (node X Lf Lf)) = false -> try0C @ sg X ==> none ThmC.
Proof.
  intros X Hf. unfold try0C. apply tagged_eval.
  pose proof (try0CC_eval X) as E. unfold optVC in E. rewrite Hf in E. exact E.
Qed.

(** ** Soundness and typing at any O declaring ThmC, Sg, PropC and Option ThmC *)
Section TSoundC.
Variable O : Combination.
Hypothesis HT : declares_ThmC O.
Hypothesis HS : declares_Sg O.
Hypothesis HP : declares_PropC O.
Hypothesis HO : declares_OptC O.

Theorem try2C_decl_sound : decl_sound O try2C_nm D_try2C.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC try2CC_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (tryE2C_ok _ _ U)) as EU.
  unfold tryEV2C in EU. destruct (combination_eq_dec U _) as [EU'|]; [|discriminate]. injection EU as EV. subst V.
  rewrite EU' in Hv. clear EU'.
  destruct (pair_type_inv O v _ _ Hv) as [x [v12 [-> [Hx H12]]]].
  apply (sg_value O HS) in Hx. subst x.
  destruct (pair_type_inv O v12 _ _ H12) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (ThmC_holds_O O HT HS HP v1 Hv1) as [J1 [c1 [-> [_ [H1 _]]]]].
  destruct (ThmC_holds_O O HT HS HP v2 Hv2) as [J2 [c2 [-> [_ [H2 _]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (try2CC_eval _ _ _ _ _)) as ->.
  unfold optVC. destruct (isFk (rv (R3c (PU1 U)) J1 J2)) eqn:Hf; [|exact (noneC_typed O HO)].
  apply (someC_typed O HO).
  assert (E : chkS4 (node (R3c (PU1 U)) c1 c2) = rv (R3c (PU1 U)) J1 J2) by (rewrite chkS4_node, H1, H2; reflexivity).
  apply (ThmC_intro_O O HT HS); [exact E|].
  destruct (chkR4_sound _ _ (chkS4_chkR4 (node (R3c (PU1 U)) c1 c2))) as [E0|[_ V]];
    [rewrite E in E0; rewrite E0 in Hf; discriminate Hf|rewrite <- E; exact V].
Qed.

Theorem try0C_decl_sound : decl_sound O try0C_nm D_try0C.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC try0CC_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (tryE0C_ok _ _ U)) as EU.
  unfold tryEV0C in EU. destruct (combination_eq_dec U _) as [EU'|]; [|discriminate]. injection EU as EV. subst V.
  rewrite EU' in Hv. apply (sg_value O HS) in Hv. subst v.
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (try0CC_eval _)) as ->.
  unfold optVC. destruct (isFk (chkS4 (node (R3c U) Lf Lf))) eqn:Hf; [|exact (noneC_typed O HO)].
  apply (someC_typed O HO).
  apply (ThmC_intro_O O HT HS); [reflexivity|].
  destruct (chkR4_sound _ _ (chkS4_chkR4 (node (R3c U) Lf Lf))) as [E0|[_ V]];
    [rewrite E0 in Hf; discriminate Hf|exact V].
Qed.

Hypothesis HY2 : O @ try2C_nm @r tp O ==> Sm D_try2C.
Hypothesis HY0 : O @ try0C_nm @r tp O ==> Sm D_try0C.

Theorem try2C_typed : infer O @ try2C ==> Sm ('label[try2C_nm]).
Proof. exact (genRF_typed O HS try2CC tryE2C try2C_nm try2CC_ok HY2). Qed.
Theorem try0C_typed : infer O @ try0C ==> Sm ('label[try0C_nm]).
Proof. exact (genRF_typed O HS try0CC tryE0C try0C_nm try0CC_ok HY0). Qed.

Theorem try2C_type : forall X, tp O @ 'label[try2C_nm] @r (Sg X '* (ThmC '* ThmC)) ==> Sm (Option ThmC).
Proof.
  intros X. eapply tp_abs; [exact HY2|]. apply elim_of_fwd.
  pose proof (tryE2C_ok try2C_nm (tp O) (Sg X '* (ThmC '* ThmC))) as E. unfold tryEV2C in E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction n; reflexivity].
Qed.
Theorem try0C_type : forall X, tp O @ 'label[try0C_nm] @r Sg X ==> Sm (Option ThmC).
Proof.
  intros X. eapply tp_abs; [exact HY0|]. apply elim_of_fwd.
  pose proof (tryE0C_ok try0C_nm (tp O) (Sg X)) as E. unfold tryEV0C in E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction n; reflexivity].
Qed.

(** applications as expressions *)
Definition tryApp2C (X e1 e2 : Combination) : Combination := Fk (Sm try2C) (pairE (Sm (sg X)) (pairE e1 e2)).
Definition tryApp0C (X : Combination) : Combination := Fk (Sm try0C) (Sm (sg X)).

Theorem tryApp2C_typed : forall X e1 e2, infer_expression O @ e1 ==> Sm ThmC -> infer_expression O @ e2 ==> Sm ThmC ->
  infer_expression O @ tryApp2C X e1 e2 ==> Sm (Option ThmC).
Proof.
  intros X e1 e2 T1 T2. eapply ie_fork; [apply ie_stem, try2C_typed| |apply try2C_type].
  apply pairE_typed; [apply ie_stem, sg_typed_one, HS|apply pairE_typed; assumption].
Qed.
Theorem tryApp0C_typed : forall X, infer_expression O @ tryApp0C X ==> Sm (Option ThmC).
Proof. intros X. eapply ie_fork; [apply ie_stem, try0C_typed|apply ie_stem, sg_typed_one, HS|apply try0C_type]. Qed.
End TSoundC.

Lemma tryApp2C_eval : forall X e1 e2 v1 v2 w, e1 ==> v1 -> e2 ==> v2 ->
  try2C @ (sg X '* (v1 '* v2)) ==> w -> tryApp2C X e1 e2 ==> w.
Proof.
  intros X e1 e2 v1 v2 w E1 E2 H.
  eapply eval_pair; [apply eval_val|apply pairE_eval; [apply eval_val|apply pairE_eval; [exact E1|exact E2]]|exact H].
Qed.
Lemma tryApp0C_eval : forall X w, try0C @ sg X ==> w -> tryApp0C X ==> w.
Proof. intros X w H. apply eval_arg_value with (v2 := sg X); [apply eval_val|exact H]. Qed.

(** ** 3. The ontology O_R10 = O_R9 rows + Option ThmC, try2C, try0C *)
Definition rows_R10 : list (Combination * Combination) :=
  [(thmP_nm, D_ThmP); (rule2P_nm, D_rule2P); (rule0P_nm, D_rule0P); (prop_nm, D_Prop); (conclP_nm, D_conclP);
   (propC_nm, D_PropC); (thmC_nm, D_ThmC); (rule2C_nm, D_rule2C); (rule0C_nm, D_rule0C); (conclC_nm, D_conclC);
   (opt_tag (code ThmC), D_opt (code ThmC)); (try2C_nm, D_try2C); (try0C_nm, D_try0C)].
Definition O_R10 : Combination := alt sg_entry (rows rows_R10).

Lemma rows_R10_partial : forall n, exists p, rows rows_R10 @ n ==> p.
Proof. intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_R10 n Lf)) as [p [Hp _]]. eexists; exact Hp. Qed.

Lemma O_R10_inv : forall n a D, O_R10 @ n @r a ==> Sm D ->
  (exists x, n = Fk sg_nm x /\ D = D_Sg) \/ lookup rows_R10 n = Some D.
Proof.
  intros n a D H. unfold O_R10 in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - injection E as <-. left. exact (sg_entry_inv _ _ _ H1).
  - right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_R10 n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Local Ltac row10 n := unfold O_R10; apply alt_none; [apply sg_entry_miss; reflexivity|exact (rows_spec rows_R10 n (tp O_R10))].
Lemma O_R10_rowT : declares_ThmP O_R10. Proof. unfold declares_ThmP. row10 thmP_nm. Qed.
Lemma O_R10_rowP : declares_Prop O_R10. Proof. unfold declares_Prop. row10 prop_nm. Qed.
Lemma O_R10_rowPC : declares_PropC O_R10. Proof. unfold declares_PropC. row10 propC_nm. Qed.
Lemma O_R10_rowTC : declares_ThmC O_R10. Proof. unfold declares_ThmC. row10 thmC_nm. Qed.
Lemma O_R10_row2C : O_R10 @ rule2C_nm @r tp O_R10 ==> Sm D_rule2C. Proof. row10 rule2C_nm. Qed.
Lemma O_R10_row0C : O_R10 @ rule0C_nm @r tp O_R10 ==> Sm D_rule0C. Proof. row10 rule0C_nm. Qed.
Lemma O_R10_rowCC : O_R10 @ conclC_nm @r tp O_R10 ==> Sm D_conclC. Proof. row10 conclC_nm. Qed.
Lemma O_R10_rowO : declares_OptC O_R10. Proof. unfold declares_OptC. row10 (opt_tag (code ThmC)). Qed.
Lemma O_R10_rowY2 : O_R10 @ try2C_nm @r tp O_R10 ==> Sm D_try2C. Proof. row10 try2C_nm. Qed.
Lemma O_R10_rowY0 : O_R10 @ try0C_nm @r tp O_R10 ==> Sm D_try0C. Proof. row10 try0C_nm. Qed.

Lemma O_R10_Sg : declares_Sg O_R10.
Proof.
  intros x D. split.
  - intros H. destruct (O_R10_inv _ _ _ H) as [[x' [_ ->]]|E]; [reflexivity|discriminate E].
  - intros ->. unfold O_R10. apply alt_some; [apply sg_entry_hit|apply rows_R10_partial].
Qed.

Theorem O_R10_declares : declares_ThmP O_R10 /\ declares_Sg O_R10 /\ declares_Prop O_R10 /\
  declares_ThmC O_R10 /\ declares_PropC O_R10 /\ declares_OptC O_R10.
Proof. exact (conj O_R10_rowT (conj O_R10_Sg (conj O_R10_rowP (conj O_R10_rowTC (conj O_R10_rowPC O_R10_rowO))))). Qed.

Theorem O_R10_sound : ontology_sound O_R10.
Proof.
  destruct O_R10_declares as [HT [HS [HP [HTC [HPC HO]]]]].
  intros n D H. destruct (O_R10_inv _ _ _ H) as [[x [-> ->]]|HL]; [apply sg_decl_sound|].
  apply r89.lookup_In in HL. unfold rows_R10 in HL. cbn [In] in HL.
  destruct HL as [HL|[HL|[HL|[HL|[HL|[HL|[HL|[HL|[HL|[HL|[HL|[HL|[HL|[]]]]]]]]]]]]]]; injection HL as <- <-;
    [apply thmP_decl_sound|exact (rule2P_decl_sound O_R10 HT HS HP)|exact (rule0P_decl_sound O_R10 HT HS)
    |apply prop_decl_sound|exact (conclP_decl_sound O_R10 HT HS HP)
    |apply propC_decl_sound|apply thmC_decl_sound|exact (rule2C_decl_sound O_R10 HTC HS HPC)
    |exact (rule0C_decl_sound O_R10 HTC HS)|exact (conclC_decl_sound O_R10 HTC HS HPC)
    |apply BigStep.data_types.opt_decl_sound
    |exact (try2C_decl_sound O_R10 HTC HS HPC HO)|exact (try0C_decl_sound O_R10 HTC HS HO)].
Qed.

(** ** Commutativity (r137 commP_built), at ThmC *)
Definition thmC_lemA : Combination := thmC_of J_lemA r132.cert_lemA.
Definition thmC_lemB : Combination := thmC_of J_lemB r132.cert_lemB.
Definition lemABC (c : Combination) : option Combination :=
  if ceq c r132.cert_lemA then Some (Sm thmC_lemA) else
  if ceq c r132.cert_lemB then Some (Sm thmC_lemB) else None.
Definition commC : Combination := replayCL lemABC r132.cert_comm.
Theorem commC_built : infer_expression O_R10 @ commC ==> Sm ThmC /\ exists c', commC ==> thmC_of J_comm c'.
Proof.
  destruct O_R10_declares as [_ [HS [_ [HTC [HPC _]]]]].
  assert (HL : forall c e, lemABC c = Some e -> isFk (chkS4 c) = true -> goodC O_R10 c e).
  { intros c e E _. unfold lemABC in E.
    destruct (ceq c r132.cert_lemA) eqn:EA; [apply ceq_iff in EA; subst c; injection E as <-|].
    - exists r132.cert_lemA. rewrite r132.lemA_check.
      split; [apply eval_val|split; [reflexivity|apply ie_stem]].
      apply (ThmC_intro_O O_R10 HTC HS); [exact r132.lemA_check|reflexivity].
    - destruct (ceq c r132.cert_lemB) eqn:EB; [apply ceq_iff in EB; subst c; injection E as <-|discriminate E].
      exists r132.cert_lemB. rewrite r132.lemB_check.
      split; [apply eval_val|split; [reflexivity|apply ie_stem]].
      apply (ThmC_intro_O O_R10 HTC HS); [exact r132.lemB_check|reflexivity]. }
  pose proof r132.plus_comm_check as C.
  destruct (replayCL_ok O_R10 HS O_R10_row2C O_R10_row0C lemABC HL r132.cert_comm) as [c' [E [_ T]]];
    [rewrite C; reflexivity|].
  rewrite C in E. split; [exact T|exists c'; exact E].
Qed.
Theorem conclC_comm : infer_expression O_R10 @ Fk (Sm conclC) commC ==> Sm PropC /\
  Fk (Sm conclC) commC ==> propC_of J_comm.
Proof.
  destruct commC_built as [T [c' E]].
  split; [exact (conclC_app_typed O_R10 O_R10_Sg O_R10_rowCC _ T)|].
  eapply eval_pair; [apply eval_val|exact E|apply conclC_eval].
Qed.

(** ** Examples (r138), at ThmC *)
Definition reflC : Combination := app0C X_rf.
Definition try_trans_okC : Combination := tryApp2C X_tr x0C reflC.
Definition try_trans_badC : Combination := tryApp2C X_tr x0C x0C.

Lemma x0C_good10 : goodC O_R10 r102.cert_x0' x0C.
Proof. apply (replayC_ok O_R10 O_R10_Sg O_R10_row2C O_R10_row0C). rewrite cert_x0_check4. reflexivity. Qed.
Lemma reflC_good10 : goodC O_R10 c_rf reflC.
Proof.
  rewrite <- node_rf. apply (app0C_good O_R10 O_R10_Sg O_R10_row0C). rewrite node_rf, c_rf_check. reflexivity.
Qed.

Theorem try_trans_someC :
  infer_expression O_R10 @ try_trans_okC ==> Sm (Option ThmC) /\
  exists c, try_trans_okC ==> some ThmC (thmC_of J_x0P c) /\ chkS4 c = J_x0P.
Proof.
  destruct x0C_good10 as [c1 [E1 [K1 T1]]]. destruct reflC_good10 as [c2 [E2 [K2 T2]]].
  rewrite cert_x0_check4 in E1, K1. rewrite c_rf_check in E2, K2.
  split; [exact (tryApp2C_typed O_R10 O_R10_Sg O_R10_rowY2 _ _ _ T1 T2)|].
  exists (node X_tr c1 c2). split.
  - eapply tryApp2C_eval; [exact E1|exact E2|]. rewrite <- rv_tr_fits at 1.
    apply try2C_eval_some. rewrite rv_tr_fits. reflexivity.
  - rewrite chkS4_node, K1, K2. exact rv_tr_fits.
Qed.

Theorem try_trans_noneC :
  infer_expression O_R10 @ try_trans_badC ==> Sm (Option ThmC) /\ try_trans_badC ==> none ThmC.
Proof.
  destruct x0C_good10 as [c1 [E1 [K1 T1]]]. rewrite cert_x0_check4 in E1.
  split; [exact (tryApp2C_typed O_R10 O_R10_Sg O_R10_rowY2 _ _ _ T1 T1)|].
  eapply tryApp2C_eval; [exact E1|exact E1|]. apply try2C_eval_none. exact (f_equal isFk rv_tr_mismatch).
Qed.

Theorem try_refl_someC : infer_expression O_R10 @ tryApp0C X_rf ==> Sm (Option ThmC) /\
  tryApp0C X_rf ==> some ThmC (thmC_of J_rfP c_rf).
Proof.
  split; [exact (tryApp0C_typed O_R10 O_R10_Sg O_R10_rowY0 X_rf)|].
  apply tryApp0C_eval.
  replace (thmC_of J_rfP c_rf) with (thmC_of (chkS4 (node X_rf Lf Lf)) (node X_rf Lf Lf))
    by (rewrite node_rf, c_rf_check; reflexivity).
  apply try0C_eval_some.
  rewrite node_rf, c_rf_check. reflexivity.
Qed.

Theorem try_trans0_noneC : infer_expression O_R10 @ tryApp0C X_tr ==> Sm (Option ThmC) /\
  tryApp0C X_tr ==> none ThmC.
Proof.
  split; [exact (tryApp0C_typed O_R10 O_R10_Sg O_R10_rowY0 X_tr)|].
  apply tryApp0C_eval, try0C_eval_none. rewrite chk_tr0. reflexivity.
Qed.

From Stdlib Require Import NArith.
Eval vm_compute in (r99.nsize try2CC, r99.nsize rule2CC, r99.nsize try0CC, r99.nsize rule0CC,
  r99.nsize tryGC, r99.nsize mkSomeC, r99.nsize mkNoneC, r99.nsize tryE2C, r99.nsize tryE0C).
Eval vm_compute in (r99.nsize try2PC, r99.nsize try0PC, r99.nsize tryG).

Definition r140_results := (replayCL_ok, noneC_typed, someC_typed, tryGC_ok,
  (try2C_eval_some, try2C_eval_none, try0C_eval_some, try0C_eval_none),
  (try2C_decl_sound, try0C_decl_sound, try2C_typed, try0C_typed, try2C_type, try0C_type),
  (O_R10_declares, O_R10_sound),
  (commC_built, conclC_comm),
  (try_trans_someC, try_trans_noneC, try_refl_someC, try_trans0_noneC)).
Print Assumptions r140_results.
