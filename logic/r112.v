(** * r112 (2026-12-04): proof_ontology4, stage D: the ontology.
    One family, Pf4 (name 106), its template generators sym, trans, pre, indN,
    bcase, andI, mp (107-113), and allT4 (114), which builds
    code (Pf4[EqJ N f g]) from quoted programs.  No Prop, Thm2, concl or chkBP:
    a theorem is a value of Pf4[ThmJ s p]. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From BigStep Require identifiers lists department.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Meta Require m19.
From Reflect Require r85 r89 r91.
From Reflect Require Import r1 r92 r97 r98 r101 r103 r104 r108 r109 r110 r111.
Open Scope string_scope.

Local Notation L := BigStep.functions.left_of.
Local Notation R := BigStep.functions.right_of.

Local Opaque qP dqP get_l get_r get_s equal get_par chkSF4 chkHF extQ4_1 subQF.

(** ** allT4: the proposition code (Pf4[EqJ N f g]), built from the quoted programs *)
Definition allT4_nm : Combination := Nat.iter 114 Sm Lf.
Definition propPf4 (x y : Combination) : Combination :=
  Fk (Fk Lf Lf) (Fk pf4_nm (Fk (Fk Lf (Fk (Fk Lf (Fk (Fk x y) Lf)) Lf)) Lf)).
Lemma propPf4_q : forall f g, propPf4 (qT f) (qT g) = identifiers.code (Pf4 (EqJ sN f g)).
Proof. intros f g. unfold Pf4. rewrite (identifiers.code_label _ (pf4_name_concrete _)). reflexivity. Qed.

Definition allc4 : Combination := Eval cbv -[pf4_nm] in to_tree (star "v"
  (fk (Val (Fk Lf Lf)) (fk (Val pf4_nm) (fk (fk (Val Lf) (fk (fk (Val Lf)
      (fk (fk (Val 'fst @@ (Val 'snd @@ Ref "v")) (Val 'snd @@ (Val 'snd @@ Ref "v"))) (Val Lf))) (Val Lf))) (Val Lf))))).
Definition allT4 : Combination := 'tagged[allc4, allT4_nm].
Lemma allc4_concrete : concreteb allc4 = true.
Proof. vm_compute. reflexivity. Qed.

Definition allT4_elim : Combination := Eval cbv -[equal qP dqP get_l get_r get_s pf4_nm r85.cN] in to_tree
  (star "n" (star "a" (star "U"
    (star "x" (star "y"
      (Val equal @@ (Val r85.cN ''* ((Val qP @@ (Val dqP @@ Ref "x")) ''* (Val qP @@ (Val dqP @@ Ref "y"))))
         @@ Ref "U"
         @@ sm (fk (Val (Fk Lf Lf)) (fk (Val pf4_nm) (fk (fk (Val Lf) (fk (fk (Val Lf) (fk (fk (Ref "x") (Ref "y")) (Val Lf))) (Val Lf))) (Val Lf))))
         @@ Val Lf))
     @@ r85.P1t (r85.P2t (Ref "U")) @@ r85.P2t (r85.P2t (Ref "U")))))).

Definition allE4 (U : Combination) : Combination :=
  let x := r85.P1 (r85.P2 U) in let y := r85.P2 (r85.P2 U) in
  if combination_eq_dec (r85.cN '* (qT (dqT x) '* qT (dqT y))) U then Sm (propPf4 x y) else Lf.

Lemma allc4_eval : forall X x y, allc4 @ (X '* (x '* y)) ==> propPf4 x y.
Proof.
  intros X x y. pose proof (snd_pair X (x '* y)) as F1. pose proof (fst_pair x y) as F2. pose proof (snd_pair x y) as F3.
  unfold allc4, propPf4. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Lemma allT4_elim_ok : forall n a U, allT4_elim @ n @r a @r U ==> allE4 U.
Proof.
  intros n a U. unfold allE4, r85.P1, r85.P2.
  pose proof (get_r_spec U) as A1. pose proof (get_r_spec (R U)) as A2.
  set (W := R (R U)) in *.
  pose proof (get_r_spec W) as A3. pose proof (get_r_spec (R W)) as A4.
  pose proof (get_l_spec W) as A5. pose proof (get_s_spec (L W)) as A6.
  pose proof (get_r_spec (stem_of (L W))) as A7. pose proof (get_r_spec (R (stem_of (L W)))) as A8.
  set (x := R (R (stem_of (L W)))) in *. set (y := R (R W)) in *.
  pose proof (dqP_ok x) as D1. pose proof (dqP_ok y) as D2.
  pose proof (r65.qP_ok (dqT x)) as Q1. pose proof (r65.qP_ok (dqT y)) as Q2.
  pose proof (equal_bt (r85.cN '* (qT (dqT x) '* qT (dqT y))) U) as E.
  destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  destruct (combination_eq_dec _ _); cbn [bt] in E2;
  unfold allT4_elim, propPf4; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Local Opaque allT4_elim allc4.

Lemma allE4_at : forall X f g, allE4 (X '* (qT f '* qT g)) =
  if combination_eq_dec X r85.cN then Sm (identifiers.code (Pf4 (EqJ sN f g))) else Lf.
Proof.
  intros X f g. unfold allE4, r85.P1, r85.P2. cbn [L R stem_of]. rewrite !dqT_qT, propPf4_q.
  destruct (combination_eq_dec X r85.cN) as [->|n].
  - destruct (combination_eq_dec _ _) as [_|n]; [reflexivity|contradiction].
  - destruct (combination_eq_dec _ _) as [e|_]; [|reflexivity].
    exfalso. apply n. pose proof (f_equal r85.P1 e) as e'. unfold r85.P1 in e'. cbn [L R stem_of] in e'. congruence.
Qed.

Lemma allE4_inv : forall U V, allE4 U = Sm V -> exists f g, U = r85.cN '* (qT f '* qT g) /\ V = identifiers.code (Pf4 (EqJ sN f g)).
Proof.
  intros U V. unfold allE4.
  destruct (combination_eq_dec _ U) as [HU|]; [|discriminate]. intro H; injection H as <-.
  exists (dqT (r85.P1 (r85.P2 U))), (dqT (r85.P2 (r85.P2 U))). split; [symmetry; exact HU|].
  pose proof (f_equal (fun W => r85.P1 (r85.P2 W)) HU) as Hx. pose proof (f_equal (fun W => r85.P2 (r85.P2 W)) HU) as Hy.
  unfold r85.P1, r85.P2 in Hx, Hy. cbn [L R stem_of] in Hx, Hy.
  fold (r85.P2 U) in Hx, Hy. fold (r85.P1 (r85.P2 U)) in Hx. fold (r85.P2 (r85.P2 U)) in Hy.
  rewrite <- propPf4_q, Hx, Hy. reflexivity.
Qed.

Lemma codePf4_concrete : forall J, concreteb (identifiers.code (Pf4 J)) = true.
Proof.
  intros J. unfold Pf4. rewrite (identifiers.code_label _ (pf4_name_concrete J)).
  cbn [concreteb label_pair negb andb]. apply pf4_name_concrete.
Qed.

Definition D_allT4 : Combination := guard1 allc4 '* allT4_elim.

Theorem allT4_decl_sound : forall O, decl_sound O allT4_nm D_allT4.
Proof.
  intros O k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec allc4 C)) as E0.
  destruct (combination_eq_dec allc4 C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact allc4_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (allT4_elim_ok _ _ U)) as EU.
  destruct (allE4_inv _ _ (eq_sym EU)) as [f [g' [-> ->]]].
  apply (concrete_type_forces O) in Hv; [subst v|apply r85.arg_concrete, r85.cN_concrete].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (allc4_eval _ _ _)) as ->.
  rewrite propPf4_q. apply concrete_is_self_typed, codePf4_concrete.
Qed.

Lemma allT4_eval : forall f g, allT4 @ (r85.cN '* (qT f '* qT g)) ==> identifiers.code (Pf4 (EqJ sN f g)).
Proof. intros f g. unfold allT4. apply tagged_eval. rewrite <- propPf4_q. apply allc4_eval. Qed.

(** ** The ontology *)
Definition rows_PO4 : list (Combination * Combination) :=
  [(sym4_nm, D_sym4); (tr4_nm, D_tr4); (pre4_nm, D_pre4); (indN4_nm, D_indN4);
   (bc4_nm, D_bc4); (andI4_nm, D_andI4); (mp4_nm, D_mp4); (allT4_nm, D_allT4)].
Definition proof_ontology4 : Combination := alt pf4_entry (rows rows_PO4).
Local Notation PO4 := proof_ontology4.

Theorem proof_ontology4_names_distinct : NoDup [pf4_nm; sym4_nm; tr4_nm; pre4_nm; indN4_nm; bc4_nm;
  andI4_nm; mp4_nm; allT4_nm].
Proof.
  repeat constructor; cbn [In]; intro H;
  repeat (destruct H as [H|H]; [discriminate H|]); exact H.
Qed.

Lemma rows_PO4_stem : forall n D, In (n, D) rows_PO4 -> exists k, n = Nat.iter k Sm Lf.
Proof.
  intros n D H. unfold rows_PO4 in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as <- _; eexists; reflexivity|]); contradiction.
Qed.

Lemma rows4_partial : forall n, exists p, rows rows_PO4 @ n ==> p.
Proof.
  intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_PO4 n Lf)) as [p [Hp _]]. eexists; exact Hp.
Qed.

Lemma PO4_Pf : forall r, PO4 @ Fk pf4_nm r @r tp PO4 ==> Sm (D_Pf4 r).
Proof. intros r. unfold proof_ontology4. apply alt_some; [apply pf4_entry_hit|apply rows4_partial]. Qed.

Lemma PO4_row : forall n D, lookup rows_PO4 n = Some D -> PO4 @ n @r tp PO4 ==> Sm D.
Proof.
  intros n D H. destruct (rows_PO4_stem n D (r89.lookup_In _ _ _ H)) as [k ->].
  unfold proof_ontology4. apply alt_none; [apply pf4_entry_miss; destruct k; reflexivity|].
  pose proof (rows_spec rows_PO4 (Nat.iter k Sm Lf) (tp PO4)) as Rr. rewrite H in Rr. exact Rr.
Qed.

Lemma PO4_inv : forall n D, PO4 @ n @r tp PO4 ==> Sm D ->
  (exists r, n = Fk pf4_nm r /\ D = D_Pf4 r) \/ lookup rows_PO4 n = Some D.
Proof.
  intros n D H; unfold proof_ontology4 in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - inversion E; subst; left; eapply pf4_entry_inv; exact H1.
  - right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_PO4 n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Lemma PO4_sym : PO4 @ sym4_nm @r tp PO4 ==> Sm D_sym4. Proof. apply PO4_row; reflexivity. Qed.
Lemma PO4_tr : PO4 @ tr4_nm @r tp PO4 ==> Sm D_tr4. Proof. apply PO4_row; reflexivity. Qed.
Lemma PO4_pre : PO4 @ pre4_nm @r tp PO4 ==> Sm D_pre4. Proof. apply PO4_row; reflexivity. Qed.
Lemma PO4_indN : PO4 @ indN4_nm @r tp PO4 ==> Sm D_indN4. Proof. apply PO4_row; reflexivity. Qed.
Lemma PO4_bc : PO4 @ bc4_nm @r tp PO4 ==> Sm D_bc4. Proof. apply PO4_row; reflexivity. Qed.
Lemma PO4_andI : PO4 @ andI4_nm @r tp PO4 ==> Sm D_andI4. Proof. apply PO4_row; reflexivity. Qed.
Lemma PO4_mp : PO4 @ mp4_nm @r tp PO4 ==> Sm D_mp4. Proof. apply PO4_row; reflexivity. Qed.
Lemma PO4_allT4 : PO4 @ allT4_nm @r tp PO4 ==> Sm D_allT4. Proof. apply PO4_row; reflexivity. Qed.

Lemma PO4_HP : forall r D, PO4 @ Fk pf4_nm r @r tp PO4 ==> Sm D -> D = D_Pf4 r.
Proof. intros r D H. pose proof (eval_deterministic _ _ H _ (PO4_Pf r)) as E. injection E as ->. reflexivity. Qed.

(** ** Soundness *)
Theorem proof_ontology4_sound : ontology_sound proof_ontology4.
Proof.
  intros n D H. destruct (PO4_inv n D H) as [[r [-> ->]]|HL]; [apply pf4_decl_sound|].
  destruct (generators4_sound PO4 PO4_HP PO4_Pf) as (Gs & Gt & Gp & Gn & Gb & Ga & Gm).
  apply r89.lookup_In in HL. unfold rows_PO4 in HL. cbn [In] in HL.
  repeat (destruct HL as [HL|HL]; [injection HL as <- <-|]); [..|contradiction].
  - exact Gs.
  - exact Gt.
  - exact Gp.
  - exact Gn.
  - exact Gb.
  - exact Ga.
  - exact Gm.
  - apply allT4_decl_sound.
Qed.

(** ** Logical soundness *)
Theorem proof_ontology4_logically_sound : forall v J, infer PO4 @ v ==> Sm (Pf4 J) -> holdsJ J /\ validJ J = true.
Proof. intros v J H. destruct (Pf4_holds_O PO4 PO4_HP v J H) as [_ [_ [_ [_ [_ U]]]]]. exact U. Qed.

(** ** Parametrised over any ontology *)
Definition declares_Pf4 (O : Combination) : Prop :=
  forall r D, O @ Fk pf4_nm r @r tp O ==> Sm D <-> D = D_Pf4 r.

Theorem Pf4_logically_sound : forall O, declares_Pf4 O ->
  forall v J, infer O @ v ==> Sm (Pf4 J) -> holdsJ J /\ validJ J = true.
Proof.
  intros O HP v J H.
  destruct (Pf4_holds_O O (fun r D H => proj1 (HP r D) H) v J H) as [_ [_ [_ [_ [_ U]]]]]. exact U.
Qed.

Theorem typed_Pf4s_are_judgements : forall O, ontology_sound O -> declares_Pf4 O ->
  forall e w J, infer_expression O @ e ==> Sm (Pf4 J) -> e ==> w -> holdsJ J /\ validJ J = true.
Proof.
  intros O HO HP e w J H He.
  exact (Pf4_logically_sound O HP w J (r91.expression_sound O HO e w _ H He)).
Qed.

(** Typed theorems are true: p returns tt at every value of s. *)
Theorem Thm4_sound : forall O, declares_Pf4 O ->
  forall v s p, infer O @ v ==> Sm (Pf4 (ThmJ s p)) -> validS s = true /\ forall a, vals s a -> p @ a ==> tt.
Proof.
  intros O HP v s p H. destruct (Pf4_logically_sound O HP v _ H) as [K V].
  split; [exact V|]. intros a Ha. apply (K a Ha). apply K_iff. reflexivity.
Qed.

Theorem Pf4_intro_any : forall O, declares_Pf4 O ->
  forall c J, chkS4 c = J -> isFk J = true -> infer O @ 'tagged['K1 (qT c), pf4_name J] ==> Sm (Pf4 J).
Proof. intros O HP c J H Hf. exact (Pf4_intro_O O (fun r => proj2 (HP r (D_Pf4 r)) eq_refl) c J H Hf). Qed.

Theorem proof_ontology4_instance : ontology_sound proof_ontology4 /\ declares_Pf4 proof_ontology4.
Proof.
  split; [exact proof_ontology4_sound|].
  intros r D. split; [apply PO4_HP|intros ->; apply PO4_Pf].
Qed.

(** ** Type theorems at proof_ontology4 *)
Theorem allT4_type_PO4 : forall f g,
  tp PO4 @ 'label[allT4_nm] @r (r85.cN '* (qT f '* qT g)) ==> Sm (identifiers.code (Pf4 (EqJ sN f g))).
Proof.
  intros f g. eapply tp_abs; [exact PO4_allT4|]. apply elim_of_fwd.
  pose proof (allT4_elim_ok allT4_nm (tp PO4) (r85.cN '* (qT f '* qT g))) as E0.
  rewrite allE4_at in E0. destruct (combination_eq_dec r85.cN r85.cN) as [_|n]; [exact E0|contradiction].
Qed.
Theorem allT4_refuses_PO4 : forall X f g, X <> r85.cN ->
  tp PO4 @ 'label[allT4_nm] @r (X '* (qT f '* qT g)) ==> Lf.
Proof.
  intros X f g HX. eapply tp_abs; [exact PO4_allT4|]. apply elim_of_fwd.
  pose proof (allT4_elim_ok allT4_nm (tp PO4) (X '* (qT f '* qT g))) as E0.
  rewrite allE4_at in E0. destruct (combination_eq_dec X r85.cN) as [|_]; [contradiction|exact E0].
Qed.
Definition sym4_type_PO4 := sym4_type PO4 PO4_sym.
Definition tr4_type_PO4 := tr4_type PO4 PO4_tr.
Definition pre4_type_PO4 := pre4_type PO4 PO4_pre.
Definition indN4_type_PO4 := indN4_type PO4 PO4_indN.
Definition bc4_type_PO4 := bc4_type PO4 PO4_bc.
Definition andI4_type_PO4 := andI4_type PO4 PO4_andI.
Definition mp4_type_PO4 := mp4_type PO4 PO4_mp.
Definition trans4_mismatch_PO4 := trans4_mismatch PO4 PO4_tr.
Definition instance4_refusal_PO4 := instance4_refusal PO4 PO4_pre.
Definition mp4_refusal_PO4 := mp4_refusal PO4 PO4_mp.
Definition andI4_refusal_PO4 := andI4_refusal PO4 PO4_andI.

Definition r112_results := (proof_ontology4_sound, proof_ontology4_names_distinct, proof_ontology4_logically_sound,
  allT4_decl_sound, allT4_type_PO4, allT4_refuses_PO4,
  (sym4_type_PO4, tr4_type_PO4, pre4_type_PO4, indN4_type_PO4, bc4_type_PO4, andI4_type_PO4,
   mp4_type_PO4), (trans4_mismatch_PO4, instance4_refusal_PO4, mp4_refusal_PO4, andI4_refusal_PO4),
  Pf4_logically_sound, typed_Pf4s_are_judgements, Thm4_sound, Pf4_intro_any, proof_ontology4_instance).
Print Assumptions r112_results.
