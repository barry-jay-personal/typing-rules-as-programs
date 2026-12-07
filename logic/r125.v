(** * r125 (2026-12-05): theorems as one abstract type, flat (the HOL story, on src_type42).
      Thm = label[Fk thm_nm Lf],   thm_nm = Sm^123 Lf,   a theorem: tagged[sg c, Fk thm_nm Lf].
    As in HOL, there is one type of theorems, and a theorem's proposition is not in its type:
    it is what the checker chkSF4 (r110) computes from the certificate c, held raw in the
    singleton sg c (r119).  The guard reads c from the carrier's TYPE Sg[c] and admits when
    chkSF4 maps c to a fork (a judgement); the eliminator refuses.  Contrast r120, where the
    judgement is in the name of the type Pf[J].  No quotation.  The family parameter r is
    ignored by the guard; Thm is its member at Lf. *)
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

(** ** The type *)
Definition thm_nm : Combination := Nat.iter 123 Sm Lf.
Definition Thm : Combination := 'label[Fk thm_nm Lf].

(** guard, on a carrier type F: F = Sg[c] and chkSF4 c is a fork *)
Definition thmg_prog : Combination := Eval cbv -[chkSF4 get_label get_par sg_nm] in to_tree (star "r" (star "F"
  (''onStem1 (star "m" (''onStem1 (star "c"
        (case3 (Val chkSF4 @@ Ref "c") (Val 'KI) "u" (Val 'KI) "x" "y" (Val 'K)))
      @@ (Val (get_par sg_nm) @@ Ref "m")))
   @@ (Val get_label @@ Ref "F")))).
Definition thm_guard (r : Combination) : Combination := 'wait[thmg_prog, r].
Definition D_Thm (r : Combination) : Combination := thm_guard r '* thm_elim.

Definition thm_entry : Combination := Eval cbv -[get_par thm_nm thmg_prog thm_elim] in to_tree
  (star "n" (star "a"
    (''onStem1 (star "r" (Val Lf @@ (''wait[Val thmg_prog, Ref "r"] ''* Val thm_elim)))
       @@ (Val (get_par thm_nm) @@ Ref "n")))).

Local Opaque chkSF4 chkHF get_par get_label get_tagged.

Lemma thm_guard_hit : forall c r, isFk (chkS4 c) = true -> thm_guard r @ Sg c ==> 'K.
Proof.
  intros c r Hf. unfold thm_guard. apply wait_eval.
  pose proof (get_label_spec (Sg c)) as K1; cbn [label_of opt Sg] in K1.
  pose proof (get_par_spec sg_nm (Fk sg_nm c)) as K2; cbn [par_of] in K2.
  destruct (combination_eq_dec sg_nm sg_nm) as [_|C]; [|contradiction]; cbn [opt] in K2.
  pose proof (chkSF4_ok c) as K3.
  destruct (chkS4 c) as [| |x y]; try discriminate.
  unfold thmg_prog, Sg; run.
Qed.

Local Ltac refute_guard H := unfold thmg_prog in H; repeat (crunch; detx).

Lemma thm_guard_inv : forall r F, thm_guard r @ F ==> 'K ->
  exists c, F = Sg c /\ isFk (chkS4 c) = true.
Proof.
  intros r F H. unfold thm_guard in H. apply wait_eval_inv in H.
  pose proof (get_label_spec F) as K1.
  destruct (label_of F) as [m|] eqn:EL; cbn [opt] in K1; [|refute_guard H].
  apply label_of_some in EL. subst F.
  pose proof (get_par_spec sg_nm m) as K2.
  destruct (par_of sg_nm m) as [c|] eqn:EP; cbn [opt] in K2; [|refute_guard H].
  apply par_of_some in EP. subst m.
  pose proof (chkSF4_ok c) as K3.
  destruct (chkS4 c) as [|u|x y] eqn:EC; [refute_guard H|refute_guard H|].
  exists c. split; [reflexivity|]. rewrite EC. reflexivity.
Qed.

Lemma thm_decl_sound : forall O r, decl_sound O (Fk thm_nm r) (D_Thm r).
Proof.
  intros O r. apply decl_sound_by_typing_values. intros C U V _ HE.
  exfalso. exact (thm_elim_refuses _ _ _ _ _ HE).
Qed.

Lemma thm_entry_inv : forall n a D, thm_entry @ n @r a ==> Sm D -> exists r, n = Fk thm_nm r /\ D = D_Thm r.
Proof.
  intros n a D H; unfold thm_entry in H.
  pose proof (get_par_spec thm_nm n) as Hp.
  destruct (par_of thm_nm n) as [r|] eqn:Ep; cbn [opt] in Hp; crunch.
  eexists; split; [apply par_of_some; eassumption|reflexivity].
Qed.
Lemma thm_entry_hit : forall r a, thm_entry @ Fk thm_nm r @r a ==> Sm (D_Thm r).
Proof.
  intros r a; unfold thm_entry.
  pose proof (get_par_spec thm_nm (Fk thm_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec thm_nm thm_nm); [|contradiction]; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Lemma thm_entry_miss : forall n a, par_of thm_nm n = None -> thm_entry @ n @r a ==> Lf.
Proof.
  intros n a H; unfold thm_entry.
  pose proof (get_par_spec thm_nm n) as Hp; rewrite H in Hp; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Definition declares_Thm (O : Combination) : Prop :=
  forall r D, O @ Fk thm_nm r @r tp O ==> Sm D <-> D = D_Thm r.

(** ** At any ontology that declares the type *)
Section ThmO.
Variable O : Combination.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

(** A theorem carries a certificate; its proposition J is what the checker computes, and J holds. *)
Theorem Thm_holds_O : declares_Thm O -> forall v, v : Thm ->
  exists x c J, v = 'tagged[x, Fk thm_nm Lf] /\ x : Sg c /\ chkS4 c = J /\ holdsJ J /\ validJ J = true.
Proof.
  intros HT v H. destruct (no_junk O v _ H) as [x [F [D [-> [Hx [HD HG]]]]]].
  apply (proj1 (HT Lf D)) in HD. subst D.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (thm_guard_inv _ _ HG') as [c [-> Hf]].
  exists x, c, (chkS4 c). split; [reflexivity|]. split; [exact Hx|]. split; [reflexivity|].
  destruct (chkR4_sound _ _ (chkS4_chkR4 c)) as [E|K].
  - rewrite E in Hf. discriminate Hf.
  - exact K.
Qed.

Theorem Thm_intro_O : declares_Thm O -> declares_Sg O ->
  forall c, isFk (chkS4 c) = true -> 'tagged[sg c, Fk thm_nm Lf] : Thm.
Proof.
  intros HT HS c Hf.
  apply (infer_tag O (sg c) (Fk thm_nm Lf) (Sg c) (D_Thm Lf)).
  - apply sg_typed_one, HS.
  - apply (proj2 (HT Lf (D_Thm Lf))); reflexivity.
  - eapply BigStep.typing.app2; [apply guard_of_pair|]. apply thm_guard_hit; assumption.
Qed.
End ThmO.

(** ** Parametrised over any ontology *)
Theorem Thm_logically_sound : forall O, declares_Thm O ->
  forall v, infer O @ v ==> Sm Thm ->
  exists c, holdsJ (chkS4 c) /\ validJ (chkS4 c) = true.
Proof.
  intros O HT v H. destruct (Thm_holds_O O HT v H) as [x [c [J [_ [_ [<- K]]]]]].
  exists c. exact K.
Qed.

Theorem typed_Thms_are_theorems : forall O, ontology_sound O -> declares_Thm O ->
  forall e w, infer_expression O @ e ==> Sm Thm -> e ==> w ->
  exists c, holdsJ (chkS4 c) /\ validJ (chkS4 c) = true.
Proof.
  intros O HO HT e w H He.
  exact (Thm_logically_sound O HT w (r91.expression_sound O HO e w _ H He)).
Qed.

(** ** An ontology declaring theorems and singletons, and examples *)
Definition O_Thm : Combination := alt thm_entry sg_entry.

Lemma O_Thm_inv : forall n a D, O_Thm @ n @r a ==> Sm D ->
  (exists r, n = Fk thm_nm r /\ D = D_Thm r) \/ (exists x, n = Fk sg_nm x /\ D = D_Sg).
Proof.
  intros n a D H. destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]].
  - injection E as <-. left. exact (thm_entry_inv _ _ _ H1).
  - right. exact (sg_entry_inv _ _ _ H2).
  - discriminate E.
Qed.

Theorem O_Thm_sound : ontology_sound O_Thm.
Proof.
  intros n D H. destruct (O_Thm_inv _ _ _ H) as [[r [-> ->]]|[x [-> ->]]];
    [apply thm_decl_sound|apply sg_decl_sound].
Qed.

Lemma thm_sg_names : forall r x, Fk thm_nm r <> Fk sg_nm x.
Proof. intros r x E. injection E as E _. vm_compute in E. discriminate E. Qed.

Theorem O_Thm_declares : declares_Thm O_Thm /\ declares_Sg O_Thm.
Proof.
  split.
  - intros r D. split.
    + intros H. destruct (O_Thm_inv _ _ _ H) as [[r' [E ->]]|[x [E _]]];
        [injection E as ->; reflexivity|symmetry in E; destruct (thm_sg_names r x); exact (eq_sym E)].
    + intros ->. unfold O_Thm. apply alt_some; [apply thm_entry_hit|].
      pose proof (get_par_spec sg_nm (Fk thm_nm r)) as Hp; cbn [par_of] in Hp.
      destruct (combination_eq_dec sg_nm thm_nm) as [E|_]; [vm_compute in E; discriminate E|]; cbn [opt] in Hp.
      eexists. unfold sg_entry. run.
  - intros x D. split.
    + intros H. destruct (O_Thm_inv _ _ _ H) as [[r [E _]]|[x' [_ ->]]]; [|reflexivity].
      destruct (thm_sg_names r x); exact (eq_sym E).
    + intros ->. unfold O_Thm. apply alt_none; [apply thm_entry_miss|apply sg_entry_hit].
      cbn [par_of]. destruct (combination_eq_dec thm_nm sg_nm) as [E|_]; [vm_compute in E; discriminate E|reflexivity].
Qed.

Theorem O_Thm_instance : ontology_sound O_Thm /\ declares_Thm O_Thm /\ declares_Sg O_Thm.
Proof. exact (conj O_Thm_sound O_Thm_declares). Qed.

(** x = x + 0 as a theorem: the r102 certificate, held raw; its proposition is computed. *)
Definition thm_x0 : Combination := 'tagged[sg r102.cert_x0', Fk thm_nm Lf].
Theorem x_plus_0_is_a_Thm : infer O_Thm @ thm_x0 ==> Sm Thm /\ chkS4 r102.cert_x0' = EqJ sN 'I r102.plus0N.
Proof.
  destruct O_Thm_declares as [HT HS]. split; [|exact cert_x0_check4].
  apply (Thm_intro_O O_Thm HT HS). rewrite cert_x0_check4. reflexivity.
Qed.

(** A forged theorem: the carrier sg c for a c that the checker rejects has no type Thm. *)
Lemma chkS4_Lf : chkS4 Lf = Lf.
Proof. vm_compute. reflexivity. Qed.
Theorem forged_has_no_type : forall O, declares_Thm O -> declares_Sg O ->
  ~ infer O @ 'tagged[sg Lf, Fk thm_nm Lf] ==> Sm Thm.
Proof.
  intros O HT HS H. destruct (Thm_holds_O O HT _ H) as [x [c [J [E [Hx [Hc [_ V]]]]]]].
  injection E as Ex. subst x.
  pose proof (sg_value O HS (sg Lf) c Hx) as Ec. unfold sg in Ec. injection Ec as <-.
  rewrite chkS4_Lf in Hc. subst J. vm_compute in V. discriminate V.
Qed.

Definition r125_results := (thm_guard_hit, thm_guard_inv, thm_decl_sound, Thm_holds_O, Thm_intro_O,
  Thm_logically_sound, typed_Thms_are_theorems, O_Thm_sound, O_Thm_declares, O_Thm_instance,
  x_plus_0_is_a_Thm, forged_has_no_type).
Print Assumptions r125_results.
