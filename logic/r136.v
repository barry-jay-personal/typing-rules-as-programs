(** * r136 (2026-12-06): a type of propositions (HOL's ML type term), and concl : ThmJ -> Prop.
      Prop = label[prop_nm],  prop_nm = Sm^136 Lf,  a proposition: prop_of J = tagged[sg J, prop_nm].
    The guard admits the carrier type Sg J exactly when validJ J (validJQ, r103): well-formed,
    truth not checked.  The eliminator refuses.  concl reads the stored judgement of a theorem
    thmJ_of J c and returns prop_of J, running no checker.  O_R6 = O_R5 (r135) + Prop + concl. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department divergence.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110 r111 r119 r120 r121 r122 r125 r133 r134 r135.
From Reflect Require r89 r91 r102 r132.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation get_s := BigStep.updates.get_s.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.
Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.

Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged cdither validJQ.

(** ** The type *)
Definition prop_nm : Combination := Nat.iter 136 Sm Lf.
Definition Prop_ : Combination := 'label[prop_nm].
Definition prop_of (J : Combination) : Combination := 'tagged[sg J, prop_nm].

Definition prop_guard : Combination := Eval cbv -[validJQ get_label get_par sg_nm] in to_tree (star "F"
  (''onStem1 (star "m" (''onStem1 (star "J" (Val validJQ @@ Ref "J")) @@ (Val (get_par sg_nm) @@ Ref "m")))
   @@ (Val get_label @@ Ref "F"))).
Definition D_Prop : Combination := prop_guard '* thm_elim.

Lemma prop_guard_hit : forall J, validJ J = true -> prop_guard @ Sg J ==> 'K.
Proof.
  intros J V.
  pose proof (get_label_spec (Sg J)) as K1; cbn [label_of opt Sg] in K1.
  pose proof (get_par_spec sg_nm (Fk sg_nm J)) as K2; cbn [par_of] in K2.
  destruct (combination_eq_dec sg_nm sg_nm) as [_|C]; [|contradiction]; cbn [opt] in K2.
  pose proof (validJQ_ok J) as K3. rewrite V in K3. cbn [bt] in K3.
  unfold prop_guard, Sg; run.
Qed.

Local Ltac refute H := unfold prop_guard in H; repeat (crunch; detx).
Lemma prop_guard_inv : forall F, prop_guard @ F ==> 'K -> exists J, F = Sg J /\ validJ J = true.
Proof.
  intros F H.
  pose proof (get_label_spec F) as K1.
  destruct (label_of F) as [m|] eqn:EL; cbn [opt] in K1; [|refute H].
  apply label_of_some in EL. subst F.
  pose proof (get_par_spec sg_nm m) as K2.
  destruct (par_of sg_nm m) as [J|] eqn:EP; cbn [opt] in K2; [|refute H].
  apply par_of_some in EP. subst m.
  pose proof (validJQ_ok J) as K3. destruct (validJ J) eqn:V; cbn [bt] in K3; [|refute H].
  exists J. split; [reflexivity|exact V].
Qed.

Lemma guard_D_Prop : forall F, guard_of @ D_Prop @r F ==> 'K -> exists J, F = Sg J /\ validJ J = true.
Proof.
  intros F H. destruct (BigStep.typing.app2_inv _ _ _ _ H) as [g [Hg H']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->. exact (prop_guard_inv _ H').
Qed.

Theorem prop_decl_sound : forall O, decl_sound O prop_nm D_Prop.
Proof.
  intros O. apply decl_sound_by_typing_values. intros C U V _ HE.
  exfalso. exact (thm_elim_refuses _ _ _ _ _ HE).
Qed.

Definition declares_Prop (O : Combination) : Prop := O @ prop_nm @r tp O ==> Sm D_Prop.

Section PropO.
Variable O : Combination.
Hypothesis HP : declares_Prop O.
Hypothesis HS : declares_Sg O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Theorem Prop_holds_O : forall v, v : Prop_ -> exists J, v = prop_of J /\ validJ J = true.
Proof.
  intros v H. destruct (no_junk O v _ H) as [x [F [D [-> [Hx [HD HG]]]]]].
  pose proof (eval_deterministic _ _ HD _ HP) as E. injection E as ->.
  destruct (guard_D_Prop _ HG) as [J [-> V]].
  pose proof (sg_value O HS x _ Hx) as ->. exists J. split; [reflexivity|exact V].
Qed.

Theorem Prop_intro_O : forall J, validJ J = true -> prop_of J : Prop_.
Proof.
  intros J V. apply (infer_tag O (sg J) prop_nm (Sg J) D_Prop).
  - apply sg_typed_one, HS.
  - exact HP.
  - eapply BigStep.typing.app2; [apply guard_of_pair|]. apply prop_guard_hit, V.
Qed.

Theorem invalid_prop_has_no_type : forall J, validJ J = false -> ~ prop_of J : Prop_.
Proof.
  intros J V H. destruct (Prop_holds_O _ H) as [J' [E V']].
  unfold prop_of in E. injection E as ->. rewrite V in V'. discriminate.
Qed.
End PropO.

(** ** concl : ThmJ -> Prop *)
Definition conclC : Combination := Eval cbv -[sg_read get_r get_l get_s prop_nm sg_nm] in
  to_tree (star "p"
    (BigStep.updates.tagger_t (Val prop_nm)
       @@ (BigStep.updates.tagger_t (fk (Val sg_nm) (Val get_l @@ CVt (Ref "p"))) @@ Val 'K))).
Lemma conclC_ok : sg_ok conclC = true. Proof. vm_compute. reflexivity. Qed.

Lemma conclC_eval : forall J c, conclC @ thmJ_of J c ==> prop_of J.
Proof.
  intros J c.
  destruct (tagged_CV (Fk J c) (Fk thmJ_nm Lf)) as (e1 & f1 & d1 & V1 & V2 & V3 & V4).
  pose proof (get_l_spec (Fk J c)) as A1. cbn [Lo] in A1.
  unfold conclC, thmJ_of, prop_of, sg in *. run.
Qed.

Definition conclE : Combination := Eval cbv -[equal] in
  to_tree (star "n" (star "a" (star "U" (Val equal @@ Ref "U" @@ Val ThmJ @@ Val (Sm Prop_) @@ Val Lf)))).
Definition conclEV (U : Combination) : Combination := if combination_eq_dec U ThmJ then Sm Prop_ else Lf.
Lemma conclE_ok : forall m a U, conclE @ m @r a @r U ==> conclEV U.
Proof.
  intros m a U. unfold conclEV.
  pose proof (equal_bt U ThmJ) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold conclE in *; run.
Qed.

Definition concl_nm : Combination := Nat.iter 137 Sm Lf.
Definition D_concl : Combination := guard1 (sty conclC) '* conclE.
Definition concl : Combination := 'tagged[conclC, concl_nm].

Theorem concl_eval : forall J c, concl @ thmJ_of J c ==> prop_of J.
Proof. intros. unfold concl. apply tagged_eval, conclC_eval. Qed.

Section ConclO.
Variable O : Combination.
Hypothesis HT : declares_ThmJ O.
Hypothesis HS : declares_Sg O.
Hypothesis HP : declares_Prop O.

Theorem concl_decl_sound : decl_sound O concl_nm D_concl.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC conclC_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (conclE_ok _ _ U)) as EU.
  unfold conclEV in EU. destruct (combination_eq_dec U _) as [->|]; [|discriminate].
  injection EU as EV. subst V.
  destruct (ThmJ_holds_O O HT HS v Hv) as [J [c' [-> [_ [_ VJ]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (conclC_eval J c')) as ->.
  apply (Prop_intro_O O HP HS), VJ.
Qed.

Hypothesis Hr : O @ concl_nm @r tp O ==> Sm D_concl.
Theorem concl_typed : infer O @ concl ==> Sm ('label[concl_nm]).
Proof. exact (genRF_typed O HS conclC conclE concl_nm conclC_ok Hr). Qed.
Theorem concl_type : tp O @ 'label[concl_nm] @r ThmJ ==> Sm Prop_.
Proof.
  eapply tp_abs; [exact Hr|]. apply elim_of_fwd.
  pose proof (conclE_ok concl_nm (tp O) ThmJ) as E. unfold conclEV in E.
  destruct (combination_eq_dec _ _) as [_|n0]; [exact E|contradiction n0; reflexivity].
Qed.
Theorem concl_refuses : forall U, U <> ThmJ -> tp O @ 'label[concl_nm] @r U ==> Lf.
Proof.
  intros U HU. eapply tp_abs; [exact Hr|]. apply elim_of_fwd.
  pose proof (conclE_ok concl_nm (tp O) U) as E. unfold conclEV in E.
  destruct (combination_eq_dec _ _) as [|_]; [contradiction|exact E].
Qed.
Theorem concl_app_typed : forall e, infer_expression O @ e ==> Sm ThmJ ->
  infer_expression O @ Fk (Sm concl) e ==> Sm Prop_.
Proof. intros e H. eapply ie_fork; [apply ie_stem, concl_typed|exact H|exact concl_type]. Qed.
End ConclO.

(** ** Item 5: the theorem guard admits only propositions *)
Theorem thmJ_guard_prop : forall r J c, thmJ_guard r @ Sg (Fk J c) ==> 'K -> prop_guard @ Sg J ==> 'K.
Proof.
  intros r J c H. destruct (thmJ_guard_inv _ _ H) as [J' [c' [E [HJ Hf]]]].
  unfold Sg in E. injection E as -> ->. apply prop_guard_hit.
  destruct (chkR4_sound _ _ (chkS4_chkR4 c')) as [E0|[_ V]]; [rewrite HJ in E0; rewrite E0 in Hf; discriminate Hf|].
  rewrite <- HJ. exact V.
Qed.

(** ** The ontology O_R6: ThmJ, Sg, rule2J, rule0J, Prop, concl *)
Definition rows_R6 : list (Combination * Combination) :=
  [(rule2J_nm, D_rule2J); (rule0J_nm, D_rule0J); (prop_nm, D_Prop); (concl_nm, D_concl)].
Definition O_R6 : Combination := alt O_J0 (rows rows_R6).

Lemma rows_R6_partial : forall n, exists p, rows rows_R6 @ n ==> p.
Proof. intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_R6 n Lf)) as [p [Hp _]]. eexists; exact Hp. Qed.

Lemma O_R6_inv : forall n a D, O_R6 @ n @r a ==> Sm D ->
  (exists r, n = Fk thmJ_nm r /\ D = D_ThmJ r) \/ (exists x, n = Fk sg_nm x /\ D = D_Sg) \/ lookup rows_R6 n = Some D.
Proof.
  intros n a D H. unfold O_R6 in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - injection E as <-. destruct (O_J0_inv _ _ _ H1) as [A|A]; [left; exact A|right; left; exact A].
  - right; right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_R6 n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Local Ltac row_tac n := unfold O_R6; apply alt_none;
  [unfold O_J0; apply alt_none; [apply thmJ_entry_miss|apply sg_entry_miss]; reflexivity
  |exact (rows_spec rows_R6 n (tp O_R6))].
Lemma O_R6_row2 : O_R6 @ rule2J_nm @r tp O_R6 ==> Sm D_rule2J. Proof. row_tac rule2J_nm. Qed.
Lemma O_R6_row0 : O_R6 @ rule0J_nm @r tp O_R6 ==> Sm D_rule0J. Proof. row_tac rule0J_nm. Qed.
Lemma O_R6_rowP : declares_Prop O_R6. Proof. unfold declares_Prop. row_tac prop_nm. Qed.
Lemma O_R6_rowC : O_R6 @ concl_nm @r tp O_R6 ==> Sm D_concl. Proof. row_tac concl_nm. Qed.

Theorem O_R6_declares : declares_ThmJ O_R6 /\ declares_Sg O_R6 /\ declares_Prop O_R6.
Proof.
  split; [|split; [|exact O_R6_rowP]].
  - intros r D. split.
    + intros H. destruct (O_R6_inv _ _ _ H) as [[r' [E ->]]|[[x [E _]]|E]].
      * injection E as ->. reflexivity.
      * destruct (thmJ_sg_names r x); exact E.
      * discriminate E.
    + intros ->. unfold O_R6. apply alt_some; [|apply rows_R6_partial].
      unfold O_J0. apply alt_some; [apply thmJ_entry_hit|].
      pose proof (get_par_spec sg_nm (Fk thmJ_nm r)) as Hp; cbn [par_of] in Hp.
      destruct (combination_eq_dec sg_nm thmJ_nm) as [E|_]; [vm_compute in E; discriminate E|]; cbn [opt] in Hp.
      eexists. unfold sg_entry. run.
  - intros x D. split.
    + intros H. destruct (O_R6_inv _ _ _ H) as [[r [E _]]|[[x' [_ ->]]|E]]; [|reflexivity|].
      * destruct (thmJ_sg_names r x); exact (eq_sym E).
      * discriminate E.
    + intros ->. unfold O_R6. apply alt_some; [|apply rows_R6_partial].
      unfold O_J0. apply alt_none; [apply thmJ_entry_miss|apply sg_entry_hit].
      cbn [par_of]. destruct (combination_eq_dec thmJ_nm sg_nm) as [E|_]; [vm_compute in E; discriminate E|reflexivity].
Qed.

Theorem O_R6_sound : ontology_sound O_R6.
Proof.
  destruct O_R6_declares as [HT [HS HP]].
  intros n D H. destruct (O_R6_inv _ _ _ H) as [[r [-> ->]]|[[x [-> ->]]|HL]];
    [apply thmJ_decl_sound|apply sg_decl_sound|].
  apply r89.lookup_In in HL. unfold rows_R6 in HL. cbn [In] in HL.
  destruct HL as [HL|[HL|[HL|[HL|[]]]]]; injection HL as <- <-;
    [exact (rule2J_decl_sound O_R6 HT HS)|exact (rule0J_decl_sound O_R6 HT HS)
    |apply prop_decl_sound|exact (concl_decl_sound O_R6 HT HS HP)].
Qed.

Theorem typed_Prop_expressions_are_valid : forall e w, infer_expression O_R6 @ e ==> Sm Prop_ -> e ==> w ->
  exists J, w = prop_of J /\ validJ J = true.
Proof.
  destruct O_R6_declares as [HT [HS HP]]. intros e w H He.
  exact (Prop_holds_O O_R6 HP HS w (r91.expression_sound O_R6 O_R6_sound e w _ H He)).
Qed.

(** ** Examples *)
Theorem prop_x0_typed : infer O_R6 @ prop_of (EqJ sN 'I r102.plus0N) ==> Sm Prop_.
Proof. destruct O_R6_declares as [_ [HS HP]]. apply (Prop_intro_O O_R6 HP HS). reflexivity. Qed.
Theorem prop_bad_sort_untyped : ~ infer O_R6 @ prop_of (EqJ (Sm (Sm Lf)) 'I 'I) ==> Sm Prop_.
Proof. destruct O_R6_declares as [_ [HS HP]]. apply (invalid_prop_has_no_type O_R6 HP HS). reflexivity. Qed.

Theorem concl_x0_built : infer_expression O_R6 @ Fk (Sm concl) x0_built ==> Sm Prop_ /\
  Fk (Sm concl) x0_built ==> prop_of (EqJ sN 'I r102.plus0N).
Proof.
  destruct O_R6_declares as [HT [HS HP]].
  destruct (replay_ok O_R6 HS O_R6_row2 O_R6_row0 r102.cert_x0') as [c' [E [_ T]]];
    [rewrite cert_x0_check4; reflexivity|].
  rewrite cert_x0_check4 in E. unfold x0_built.
  split; [exact (concl_app_typed O_R6 HS O_R6_rowC _ T)|].
  eapply eval_pair; [apply eval_val|exact E|apply concl_eval].
Qed.

Theorem concl_comm_built : infer_expression O_R6 @ Fk (Sm concl) comm_built ==> Sm Prop_ /\
  Fk (Sm concl) comm_built ==> prop_of J_comm.
Proof.
  destruct O_R6_declares as [HT [HS HP]].
  assert (HL : forall c e, lemAB c = Some e -> isFk (chkS4 c) = true -> good O_R6 c e).
  { intros c e E _. unfold lemAB in E.
    destruct (ceq c r132.cert_lemA) eqn:EA; [apply ceq_iff in EA; subst c; injection E as <-|].
    - exists r132.cert_lemA. rewrite r132.lemA_check.
      split; [apply eval_val|split; [reflexivity|apply ie_stem]].
      apply (ThmJ_intro_O O_R6 HT HS); [exact r132.lemA_check|reflexivity].
    - destruct (ceq c r132.cert_lemB) eqn:EB; [apply ceq_iff in EB; subst c; injection E as <-|discriminate E].
      exists r132.cert_lemB. rewrite r132.lemB_check.
      split; [apply eval_val|split; [reflexivity|apply ie_stem]].
      apply (ThmJ_intro_O O_R6 HT HS); [exact r132.lemB_check|reflexivity]. }
  pose proof r132.plus_comm_check as C.
  destruct (replayW_ok O_R6 HS O_R6_row2 O_R6_row0 lemAB HL r132.cert_comm) as [c' [E [_ T]]];
    [rewrite C; reflexivity|].
  rewrite C in E. unfold comm_built.
  split; [exact (concl_app_typed O_R6 HS O_R6_rowC _ T)|].
  eapply eval_pair; [apply eval_val|exact E|apply concl_eval].
Qed.

From Stdlib Require Import NArith.
Eval vm_compute in (r99.nsize prop_guard, r99.nsize conclC, r99.nsize conclE).

Definition r136_results := (prop_guard_hit, prop_guard_inv, prop_decl_sound, Prop_holds_O, Prop_intro_O,
  invalid_prop_has_no_type, conclC_ok, conclC_eval, conclE_ok, concl_eval,
  (concl_decl_sound, concl_typed, concl_type, concl_refuses, concl_app_typed, thmJ_guard_prop),
  (O_R6_declares, O_R6_sound, typed_Prop_expressions_are_valid),
  (prop_x0_typed, prop_bad_sort_untyped, concl_x0_built, concl_comm_built)).
Print Assumptions r136_results.
