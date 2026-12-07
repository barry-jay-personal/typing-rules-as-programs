(** * r120 (2026-12-05): the proof family Pf with its name raw (DESIGN_FLAT stage 2, on src_type42).
      Pf J = label[Fk pf_nm J],   pf_nm = Sm^119 Lf,   a proof: tagged[sg c, Fk pf_nm J].
    The judgement J is held raw in the name; the certificate c is held raw by the
    singleton sg c (r119).  The guard reads c from the carrier's TYPE Sg[c] and
    admits when chkSF4 (r110) maps c to exactly J; the eliminator refuses.  No
    quotation: no qT, dqT, qP or dqP.  Logical soundness needs only that O declares
    Pf; introducing a proof needs that O declares Sg as well. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110 r119.
From Reflect Require r91 r102.
Open Scope string_scope.

Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].

(** ** The family *)
Definition pf_nm : Combination := Nat.iter 119 Sm Lf.
Definition Pf (J : Combination) : Combination := 'label[Fk pf_nm J].

(** guard at J, on a carrier type F: F = Sg[c] and chkSF4 c is a fork equal to J *)
Definition pfg_prog : Combination := Eval cbv -[chkSF4 get_label get_par sg_nm equal] in to_tree (star "r" (star "F"
  (''onStem1 (star "m" (''onStem1 (star "c"
        (case3 (Val chkSF4 @@ Ref "c") (Val 'KI) "u" (Val 'KI) "x" "y"
           (Val equal @@ fk (Ref "x") (Ref "y") @@ Ref "r")))
      @@ (Val (get_par sg_nm) @@ Ref "m")))
   @@ (Val get_label @@ Ref "F")))).
Definition pf_guard (J : Combination) : Combination := 'wait[pfg_prog, J].
Definition D_Pf (J : Combination) : Combination := pf_guard J '* thm_elim.

Definition pf_entry : Combination := Eval cbv -[get_par pf_nm pfg_prog thm_elim] in to_tree
  (star "n" (star "a"
    (''onStem1 (star "r" (Val Lf @@ (''wait[Val pfg_prog, Ref "r"] ''* Val thm_elim)))
       @@ (Val (get_par pf_nm) @@ Ref "n")))).

Local Opaque equal chkSF4 chkHF get_par get_label get_tagged.

Lemma pf_guard_hit : forall c J, isFk J = true -> chkS4 c = J -> pf_guard J @ Sg c ==> 'K.
Proof.
  intros c J Hf Hc. unfold pf_guard. apply wait_eval.
  pose proof (get_label_spec (Sg c)) as K1; cbn [label_of opt Sg] in K1.
  pose proof (get_par_spec sg_nm (Fk sg_nm c)) as K2; cbn [par_of] in K2.
  destruct (combination_eq_dec sg_nm sg_nm) as [_|C]; [|contradiction]; cbn [opt] in K2.
  pose proof (chkSF4_ok c) as K3. rewrite Hc in K3.
  destruct J as [| |x y]; try discriminate.
  pose proof (equal_eq (Fk x y)) as K4. apply app2_inv in K4 as [e4 [K4 K5]].
  unfold pfg_prog, Sg; run.
Qed.

Local Ltac refute_guard H := unfold pfg_prog in H; repeat (crunch; detx).

Lemma pf_guard_inv : forall J F, pf_guard J @ F ==> 'K ->
  exists c, F = Sg c /\ isFk J = true /\ chkS4 c = J.
Proof.
  intros J F H. unfold pf_guard in H. apply wait_eval_inv in H.
  pose proof (get_label_spec F) as K1.
  destruct (label_of F) as [m|] eqn:EL; cbn [opt] in K1; [|refute_guard H].
  apply label_of_some in EL. subst F.
  pose proof (get_par_spec sg_nm m) as K2.
  destruct (par_of sg_nm m) as [c|] eqn:EP; cbn [opt] in K2; [|refute_guard H].
  apply par_of_some in EP. subst m.
  pose proof (chkSF4_ok c) as K3.
  destruct (chkS4 c) as [|u|x y] eqn:EC; [refute_guard H|refute_guard H|].
  unfold pfg_prog in H. repeat (crunch; detx).
  match goal with He : equal @ ?a ==> ?e, He2 : ?e @ ?b ==> 'K |- _ =>
    assert (Heq : equal @ a @r b ==> 'K) by (eapply eval_appl; eassumption);
    destruct (combination_eq_dec a b) as [Eab|Hne];
    [|pose proof (eval_deterministic _ _ Heq _ (equal_neq _ _ Hne)) as Ek; discriminate Ek] end.
  eexists; split; [reflexivity|]. rewrite <- Eab. split; [reflexivity|eassumption].
Qed.

Lemma pf_decl_sound : forall O J, decl_sound O (Fk pf_nm J) (D_Pf J).
Proof.
  intros O J. apply decl_sound_by_typing_values. intros C U V _ HE.
  exfalso. exact (thm_elim_refuses _ _ _ _ _ HE).
Qed.

Lemma pf_entry_inv : forall n a D, pf_entry @ n @r a ==> Sm D -> exists r, n = Fk pf_nm r /\ D = D_Pf r.
Proof.
  intros n a D H; unfold pf_entry in H.
  pose proof (get_par_spec pf_nm n) as Hp.
  destruct (par_of pf_nm n) as [r|] eqn:Ep; cbn [opt] in Hp; crunch.
  eexists; split; [apply par_of_some; eassumption|reflexivity].
Qed.
Lemma pf_entry_hit : forall r a, pf_entry @ Fk pf_nm r @r a ==> Sm (D_Pf r).
Proof.
  intros r a; unfold pf_entry.
  pose proof (get_par_spec pf_nm (Fk pf_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec pf_nm pf_nm); [|contradiction]; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Lemma pf_entry_miss : forall n a, par_of pf_nm n = None -> pf_entry @ n @r a ==> Lf.
Proof.
  intros n a H; unfold pf_entry.
  pose proof (get_par_spec pf_nm n) as Hp; rewrite H in Hp; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Definition declares_Pf (O : Combination) : Prop :=
  forall r D, O @ Fk pf_nm r @r tp O ==> Sm D <-> D = D_Pf r.

(** ** At any ontology that declares the family *)
Section PfO.
Variable O : Combination.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

(** A value of Pf[J] carries a certificate that chkS4 accepts for J; J holds and its sorts are valid. *)
Theorem Pf_holds_O : declares_Pf O -> forall v J, v : Pf J ->
  exists x c, v = 'tagged[x, Fk pf_nm J] /\ x : Sg c /\ chkS4 c = J /\ holdsJ J /\ validJ J = true.
Proof.
  intros HP v J H. destruct (no_junk O v _ H) as [x [F [D [-> [Hx [HD HG]]]]]].
  apply (proj1 (HP J D)) in HD. subst D.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (pf_guard_inv _ _ HG') as [c [-> [Hf Hc]]].
  exists x, c. split; [reflexivity|]. split; [exact Hx|]. split; [exact Hc|].
  destruct (chkR4_sound _ _ (chkS4_chkR4 c)) as [E|K]; rewrite Hc in E || rewrite Hc in K.
  - rewrite E in Hf. discriminate Hf.
  - exact K.
Qed.

(** With the singletons declared too, the carrier is sg c. *)
Corollary Pf_holds_sg : declares_Pf O -> declares_Sg O -> forall v J, v : Pf J ->
  exists c, v = 'tagged[sg c, Fk pf_nm J] /\ chkS4 c = J /\ holdsJ J /\ validJ J = true.
Proof.
  intros HP HS v J H. destruct (Pf_holds_O HP v J H) as [x [c [-> [Hx R]]]].
  rewrite (sg_value O HS x c Hx). exists c. auto.
Qed.

Theorem Pf_intro_O : declares_Pf O -> declares_Sg O ->
  forall c J, chkS4 c = J -> isFk J = true -> 'tagged[sg c, Fk pf_nm J] : Pf J.
Proof.
  intros HP HS c J Hc Hf.
  apply (infer_tag O (sg c) (Fk pf_nm J) (Sg c) (D_Pf J)).
  - apply sg_typed_one, HS.
  - apply (proj2 (HP J (D_Pf J))); reflexivity.
  - eapply BigStep.typing.app2; [apply guard_of_pair|]. apply pf_guard_hit; assumption.
Qed.
End PfO.

(** ** Parametrised over any ontology *)
Theorem Pf_logically_sound : forall O, declares_Pf O ->
  forall v J, infer O @ v ==> Sm (Pf J) -> holdsJ J /\ validJ J = true.
Proof. intros O HP v J H. destruct (Pf_holds_O O HP v J H) as [_ [_ [_ [_ [_ U]]]]]. exact U. Qed.

Theorem typed_Pfs_are_judgements : forall O, ontology_sound O -> declares_Pf O ->
  forall e w J, infer_expression O @ e ==> Sm (Pf J) -> e ==> w -> holdsJ J /\ validJ J = true.
Proof.
  intros O HO HP e w J H He.
  exact (Pf_logically_sound O HP w J (r91.expression_sound O HO e w _ H He)).
Qed.

Theorem Thm_sound : forall O, declares_Pf O ->
  forall v s p, infer O @ v ==> Sm (Pf (ThmJ s p)) -> validS s = true /\ forall a, vals s a -> p @ a ==> tt.
Proof.
  intros O HP v s p H. destruct (Pf_logically_sound O HP v _ H) as [K V].
  split; [exact V|]. intros a Ha. apply (K a Ha). apply K_iff. reflexivity.
Qed.

Theorem Pf_intro_any : forall O, declares_Pf O -> declares_Sg O ->
  forall c J, chkS4 c = J -> isFk J = true -> infer O @ 'tagged[sg c, Fk pf_nm J] ==> Sm (Pf J).
Proof. intros O HP HS. exact (Pf_intro_O O HP HS). Qed.

(** ** An ontology declaring both, and an example *)
Definition O_Pf : Combination := alt pf_entry sg_entry.

Lemma O_Pf_inv : forall n a D, O_Pf @ n @r a ==> Sm D ->
  (exists r, n = Fk pf_nm r /\ D = D_Pf r) \/ (exists x, n = Fk sg_nm x /\ D = D_Sg).
Proof.
  intros n a D H. destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]].
  - injection E as <-. left. exact (pf_entry_inv _ _ _ H1).
  - right. exact (sg_entry_inv _ _ _ H2).
  - discriminate E.
Qed.

Theorem O_Pf_sound : ontology_sound O_Pf.
Proof.
  intros n D H. destruct (O_Pf_inv _ _ _ H) as [[r [-> ->]]|[x [-> ->]]];
    [apply pf_decl_sound|apply sg_decl_sound].
Qed.

Lemma pf_sg_names : forall r x, Fk pf_nm r <> Fk sg_nm x.
Proof. intros r x E. injection E as E _. vm_compute in E. discriminate E. Qed.

Theorem O_Pf_declares : declares_Pf O_Pf /\ declares_Sg O_Pf.
Proof.
  split.
  - intros r D. split.
    + intros H. destruct (O_Pf_inv _ _ _ H) as [[r' [E ->]]|[x [E _]]];
        [injection E as ->; reflexivity|symmetry in E; destruct (pf_sg_names r x); exact (eq_sym E)].
    + intros ->. unfold O_Pf. apply alt_some; [apply pf_entry_hit|].
      pose proof (get_par_spec sg_nm (Fk pf_nm r)) as Hp; cbn [par_of] in Hp.
      destruct (combination_eq_dec sg_nm pf_nm) as [E|_]; [vm_compute in E; discriminate E|]; cbn [opt] in Hp.
      eexists. unfold sg_entry. run.
  - intros x D. split.
    + intros H. destruct (O_Pf_inv _ _ _ H) as [[r [E _]]|[x' [_ ->]]]; [|reflexivity].
      destruct (pf_sg_names r x); exact (eq_sym E).
    + intros ->. unfold O_Pf. apply alt_none; [apply pf_entry_miss|apply sg_entry_hit].
      cbn [par_of]. destruct (combination_eq_dec pf_nm sg_nm) as [E|_]; [vm_compute in E; discriminate E|reflexivity].
Qed.

Theorem O_Pf_instance : ontology_sound O_Pf /\ declares_Pf O_Pf /\ declares_Sg O_Pf.
Proof. exact (conj O_Pf_sound O_Pf_declares). Qed.

(** x = x + 0: the r102 certificate, held raw, proves the raw judgement. *)
Definition J_x0 : Combination := EqJ sN 'I r102.plus0N.
Example J_x0_not_concrete : concreteb J_x0 = false. Proof. vm_compute. reflexivity. Qed.
Definition p_x0 : Combination := 'tagged[sg r102.cert_x0', Fk pf_nm J_x0].
Theorem x_eq_x_plus_0 : infer O_Pf @ p_x0 ==> Sm (Pf J_x0).
Proof.
  destruct O_Pf_declares as [HP HS].
  apply (Pf_intro_any O_Pf HP HS); [exact cert_x0_check4|reflexivity].
Qed.

Definition r120_results := (pf_guard_hit, pf_guard_inv, pf_decl_sound, Pf_holds_O, Pf_holds_sg, Pf_intro_O,
  Pf_logically_sound, typed_Pfs_are_judgements, Thm_sound, Pf_intro_any, O_Pf_sound, O_Pf_declares, O_Pf_instance,
  J_x0_not_concrete, x_eq_x_plus_0).
Print Assumptions r120_results.
