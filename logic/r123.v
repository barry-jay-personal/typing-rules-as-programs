(** * r123 (2026-12-05): allT and proof_ontology6, flat (DESIGN_FLAT stage 5, on src_type42).
    - allTF (D4): argument cN '* (sg f '* sg g), result sg (Pf (EqJ sN f g)), typed
      Sg (Pf (EqJ sN f g)); f and g are read raw from the argument type, with no
      canonicity check; sg_read recovers the proposition.
    - proof_ontology6: Pf, Sg, the seven generators of r121, rule0F-rule2F of r122, allTF.
    - declares_PO6, proof_rules (C1-C8 at any O declaring PO6), every_rule*_6. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require r85 r89 r91 r99 r100 r102.
From Reflect Require Import r1 r92 r97 r98 r101 r103 r104 r108 r109 r110 r111 r115 r116 r119 r120 r121 r122.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation St := BigStep.updates.stem_of.
Local Notation get_s := BigStep.updates.get_s.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].

Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged.

(** ** allTF: from sg f and sg g, the singleton of the proposition Pf (EqJ sN f g) *)
Definition allTF_nm : Combination := Nat.iter 130 Sm Lf.

Definition allcF : Combination := Eval cbv -[sg_read get_r get_l get_s pf_nm sg_nm] in to_tree (star "v"
  (BigStep.updates.tagger_t (fk (Val sg_nm) (BigStep.updates.lab (fk (Val pf_nm)
      (fk (Val Lf) (fk (Val Lf) (fk (Val sg_read @@ (Val 'fst @@ (Val 'snd @@ Ref "v")))
                                    (Val sg_read @@ (Val 'snd @@ (Val 'snd @@ Ref "v")))))))))
   @@ Val 'K)).
Definition allTF : Combination := 'tagged[allcF, allTF_nm].
Lemma allcF_ok : sg_ok allcF = true. Proof. vm_compute. reflexivity. Qed.

Lemma allcF_eval : forall X f g, allcF @ (X '* (sg f '* sg g)) ==> sg (Pf (EqJ sN f g)).
Proof.
  intros X f g. pose proof (snd_pair X (sg f '* sg g)) as F1.
  pose proof (fst_pair (sg f) (sg g)) as F2. pose proof (snd_pair (sg f) (sg g)) as F3.
  pose proof (sg_read_ok f) as D1. pose proof (sg_read_ok g) as D2.
  unfold allcF, sg, Pf, EqJ in *. run.
Qed.

Definition allTF_elim : Combination := Eval cbv -[equal get_l get_r get_s sg_nm pf_nm r85.cN] in to_tree
  (star "n" (star "a" (star "U"
    (star "x" (star "y"
      (Val equal @@ (Val r85.cN ''* (BigStep.updates.lab (fk (Val sg_nm) (Ref "x"))
                                     ''* BigStep.updates.lab (fk (Val sg_nm) (Ref "y"))))
         @@ Ref "U"
         @@ sm (BigStep.updates.lab (fk (Val sg_nm) (BigStep.updates.lab (fk (Val pf_nm)
                  (fk (Val Lf) (fk (Val Lf) (fk (Ref "x") (Ref "y"))))))))
         @@ Val Lf))
     @@ R3 (r85.P1t (r85.P2t (Ref "U"))) @@ R3 (r85.P2t (r85.P2t (Ref "U"))))))).

Definition allEF (U : Combination) : Combination :=
  let x := R3c (r85.P1 (r85.P2 U)) in let y := R3c (r85.P2 (r85.P2 U)) in
  if combination_eq_dec (r85.cN '* (Sg x '* Sg y)) U then Sm (Sg (Pf (EqJ sN x y))) else Lf.

Lemma allTF_elim_ok : forall n a U, allTF_elim @ n @r a @r U ==> allEF U.
Proof.
  intros n a U. unfold allEF, r85.P1, r85.P2, R3c, Sg, Pf, EqJ.
  pose proof (get_r_spec U) as A1. pose proof (get_r_spec (Ro U)) as A2.
  set (W := Ro (Ro U)) in *.
  pose proof (get_r_spec W) as A3. pose proof (get_r_spec (Ro W)) as A4.
  pose proof (get_r_spec (Ro (Ro W))) as A3'. pose proof (get_r_spec (Ro (Ro (Ro W)))) as A4'.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro W))))) as A5'.
  pose proof (get_l_spec W) as A5. pose proof (get_s_spec (Lo W)) as A6.
  set (P0 := St (Lo W)) in *.
  pose proof (get_r_spec P0) as A7. pose proof (get_r_spec (Ro P0)) as A8.
  pose proof (get_r_spec (Ro (Ro P0))) as A9. pose proof (get_r_spec (Ro (Ro (Ro P0)))) as A10.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro P0))))) as A11.
  set (x := Ro (Ro (Ro (Ro (Ro P0))))) in *. set (y := Ro (Ro (Ro (Ro (Ro W))))) in *.
  pose proof (equal_bt (r85.cN '* ('label[Fk sg_nm x] '* 'label[Fk sg_nm y])) U) as E.
  destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  destruct (combination_eq_dec _ _); cbn [bt] in E2;
  unfold allTF_elim, r85.P1t, r85.P2t, R3 in *; run.
Qed.
Local Opaque allTF_elim allcF.

Lemma allEF_at : forall X f g, allEF (X '* (Sg f '* Sg g)) =
  if combination_eq_dec X r85.cN then Sm (Sg (Pf (EqJ sN f g))) else Lf.
Proof.
  intros X f g. unfold allEF, r85.P1, r85.P2, R3c, Sg. cbn [Lo Ro St].
  destruct (combination_eq_dec X r85.cN) as [->|n].
  - destruct (combination_eq_dec _ _) as [_|n]; [reflexivity|contradiction].
  - destruct (combination_eq_dec _ _) as [e|_]; [|reflexivity].
    exfalso. apply n. injection e as e. symmetry. exact e.
Qed.

Lemma allEF_inv : forall U V, allEF U = Sm V ->
  exists f g, U = r85.cN '* (Sg f '* Sg g) /\ V = Sg (Pf (EqJ sN f g)).
Proof.
  intros U V. unfold allEF. cbv zeta.
  destruct (combination_eq_dec _ U) as [HU|]; [|discriminate]. intro H; injection H as <-.
  eexists; eexists; split; [symmetry; exact HU|reflexivity].
Qed.

Definition D_allTF : Combination := guard1 (sty allcF) '* allTF_elim.

Theorem allTF_decl_sound : forall O, declares_Sg O -> decl_sound O allTF_nm D_allTF.
Proof.
  intros O HS k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC allcF_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (allTF_elim_ok _ _ U)) as EU.
  destruct (allEF_inv _ _ (eq_sym EU)) as [f [g [-> ->]]].
  destruct (pair_type_inv O v _ _ Hv) as [v0 [v1 [-> [Hv0 Hv1]]]].
  apply (concrete_type_forces O) in Hv0; [subst v0|exact r85.cN_concrete].
  destruct (pair_type_inv O v1 _ _ Hv1) as [a [b [-> [Ha Hb]]]].
  apply (sg_value O HS) in Ha. apply (sg_value O HS) in Hb. subst a b.
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (allcF_eval _ _ _)) as ->.
  apply (sg_typed_one O HS).
Qed.

Lemma allTF_eval : forall f g, allTF @ (r85.cN '* (sg f '* sg g)) ==> sg (Pf (EqJ sN f g)).
Proof. intros f g. unfold allTF. apply tagged_eval, allcF_eval. Qed.

(** The proposition is read back raw. *)
Lemma allTF_read : forall f g, sg_read @ sg (Pf (EqJ sN f g)) ==> Pf (EqJ sN f g).
Proof. intros. apply sg_read_ok. Qed.

Section AllTypes.
Variable O : Combination.
Hypothesis Hr : O @ allTF_nm @r tp O ==> Sm D_allTF.
Theorem allTF_type : forall f g,
  tp O @ 'label[allTF_nm] @r (r85.cN '* (Sg f '* Sg g)) ==> Sm (Sg (Pf (EqJ sN f g))).
Proof.
  intros f g. eapply tp_abs; [exact Hr|]. apply elim_of_fwd.
  pose proof (allTF_elim_ok allTF_nm (tp O) (r85.cN '* (Sg f '* Sg g))) as E0.
  rewrite allEF_at in E0. destruct (combination_eq_dec r85.cN r85.cN) as [_|n]; [exact E0|contradiction].
Qed.
Theorem allTF_refuses : forall X f g, X <> r85.cN ->
  tp O @ 'label[allTF_nm] @r (X '* (Sg f '* Sg g)) ==> Lf.
Proof.
  intros X f g HX. eapply tp_abs; [exact Hr|]. apply elim_of_fwd.
  pose proof (allTF_elim_ok allTF_nm (tp O) (X '* (Sg f '* Sg g))) as E0.
  rewrite allEF_at in E0. destruct (combination_eq_dec X r85.cN) as [|_]; [contradiction|exact E0].
Qed.
Theorem allTF_typed : declares_Sg O -> infer O @ allTF ==> Sm ('label[allTF_nm]).
Proof. intros HS. exact (genRF_typed O HS allcF allTF_elim allTF_nm allcF_ok Hr). Qed.
End AllTypes.

(** ** proof_ontology6 *)
Definition rows_PO6 : list (Combination * Combination) :=
  [(symF_nm, D_symF); (trF_nm, D_trF); (preF_nm, D_preF); (indNF_nm, D_indNF);
   (bcF_nm, D_bcF); (andIF_nm, D_andIF); (mpF_nm, D_mpF); (allTF_nm, D_allTF);
   (rule0F_nm, D_rule0F); (rule1F_nm, D_rule1F); (rule2F_nm, D_rule2F);
   (nat_nm, D_nat); (bool_nm, D_bool)].
Definition proof_ontology6 : Combination := alt O_Pf (rows rows_PO6).
Local Notation PO6 := proof_ontology6.

Theorem proof_ontology6_names_distinct : NoDup [pf_nm; sg_nm; symF_nm; trF_nm; preF_nm; indNF_nm; bcF_nm;
  andIF_nm; mpF_nm; allTF_nm; rule0F_nm; rule1F_nm; rule2F_nm; nat_nm; bool_nm].
Proof.
  repeat constructor; cbn [In]; intro H;
  repeat (destruct H as [H|H]; [discriminate H|]); exact H.
Qed.

Lemma rows_PO6_stem : forall n D, In (n, D) rows_PO6 -> exists k, n = Nat.iter k Sm Lf.
Proof.
  intros n D H. unfold rows_PO6 in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as <- _; first [eexists; reflexivity|exists 5; reflexivity|exists 4; reflexivity]|]); contradiction.
Qed.
Lemma rows_PO6_partial : forall n, exists p, rows rows_PO6 @ n ==> p.
Proof. intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_PO6 n Lf)) as [p [Hp _]]. eexists; exact Hp. Qed.
Lemma lookup_PO6_fork : forall h r, lookup rows_PO6 (Fk h r) = None.
Proof.
  intros h r. destruct (lookup rows_PO6 (Fk h r)) as [D|] eqn:E; [|reflexivity].
  destruct (rows_PO6_stem _ _ (r89.lookup_In _ _ _ E)) as [k Hk]. destruct k; discriminate Hk.
Qed.

Lemma PO6_inv : forall n a D, PO6 @ n @r a ==> Sm D ->
  (exists r, n = Fk pf_nm r /\ D = D_Pf r) \/ (exists x, n = Fk sg_nm x /\ D = D_Sg) \/ lookup rows_PO6 n = Some D.
Proof.
  intros n a D H. unfold proof_ontology6 in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - injection E as <-. destruct (O_Pf_inv _ _ _ H1) as [A|A]; [left; exact A|right; left; exact A].
  - right; right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_PO6 n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Lemma PO6_row : forall n D, lookup rows_PO6 n = Some D -> PO6 @ n @r tp PO6 ==> Sm D.
Proof.
  intros n D H. destruct (rows_PO6_stem n D (r89.lookup_In _ _ _ H)) as [k ->].
  unfold proof_ontology6. apply alt_none.
  - unfold O_Pf. apply alt_none; [apply pf_entry_miss|apply sg_entry_miss]; destruct k; reflexivity.
  - pose proof (rows_spec rows_PO6 (Nat.iter k Sm Lf) (tp PO6)) as Rr. rewrite H in Rr. exact Rr.
Qed.

Lemma PO6_Pf_Sg : declares_Pf PO6 /\ declares_Sg PO6.
Proof.
  split.
  - intros r D. split.
    + intros H. destruct (PO6_inv _ _ _ H) as [[r' [E ->]]|[[x [E _]]|E]].
      * injection E as ->. reflexivity.
      * destruct (pf_sg_names r x); exact E.
      * rewrite lookup_PO6_fork in E. discriminate.
    + intros ->. unfold proof_ontology6. apply alt_some; [|apply rows_PO6_partial].
      unfold O_Pf. apply alt_some; [apply pf_entry_hit|].
      pose proof (get_par_spec sg_nm (Fk pf_nm r)) as Hp; cbn [par_of] in Hp.
      destruct (combination_eq_dec sg_nm pf_nm) as [E|_]; [vm_compute in E; discriminate E|]; cbn [opt] in Hp.
      eexists. unfold sg_entry. run.
  - intros x D. split.
    + intros H. destruct (PO6_inv _ _ _ H) as [[r [E _]]|[[x' [_ ->]]|E]]; [|reflexivity|].
      * destruct (pf_sg_names r x); exact (eq_sym E).
      * rewrite lookup_PO6_fork in E. discriminate.
    + intros ->. unfold proof_ontology6. apply alt_some; [|apply rows_PO6_partial].
      unfold O_Pf. apply alt_none; [apply pf_entry_miss|apply sg_entry_hit].
      cbn [par_of]. destruct (combination_eq_dec pf_nm sg_nm) as [E|_]; [vm_compute in E; discriminate E|reflexivity].
Qed.

Theorem proof_ontology6_sound : ontology_sound proof_ontology6.
Proof.
  destruct PO6_Pf_Sg as [HP HS].
  intros n D H. destruct (PO6_inv n _ D H) as [[r [-> ->]]|[[x [-> ->]]|HL]];
    [apply pf_decl_sound|apply sg_decl_sound|].
  destruct (generatorsF_sound PO6 HP HS) as (Gs & Gt & Gp & Gn & Gb & Ga & Gm).
  destruct (rulesF_sound PO6 HP HS) as (R0 & R1 & R2).
  apply r89.lookup_In in HL. unfold rows_PO6 in HL. cbn [In] in HL.
  repeat (destruct HL as [HL|HL]; [injection HL as <- <-|]); [..|contradiction].
  - exact Gs.
  - exact Gt.
  - exact Gp.
  - exact Gn.
  - exact Gb.
  - exact Ga.
  - exact Gm.
  - apply (allTF_decl_sound PO6 HS).
  - exact R0.
  - exact R1.
  - exact R2.
  - apply nat_interp_sound.
  - apply bool_decl_sound.
Qed.

Theorem proof_ontology6_instance : ontology_sound proof_ontology6 /\ declares_Pf proof_ontology6 /\
  declares_Sg proof_ontology6.
Proof. exact (conj proof_ontology6_sound PO6_Pf_Sg). Qed.

(** ** What an ontology must declare *)
Definition declares_PO6 (O : Combination) : Prop :=
  declares_Pf O /\ declares_Sg O /\
  O @ symF_nm @r tp O ==> Sm D_symF /\ O @ trF_nm @r tp O ==> Sm D_trF /\
  O @ preF_nm @r tp O ==> Sm D_preF /\ O @ indNF_nm @r tp O ==> Sm D_indNF /\
  O @ bcF_nm @r tp O ==> Sm D_bcF /\
  O @ andIF_nm @r tp O ==> Sm D_andIF /\ O @ mpF_nm @r tp O ==> Sm D_mpF /\
  O @ allTF_nm @r tp O ==> Sm D_allTF /\ declares_rulesF O.

Theorem proof_ontology6_declares : declares_PO6 proof_ontology6.
Proof.
  destruct PO6_Pf_Sg as [HP HS].
  split; [exact HP|split; [exact HS|]].
  repeat split; apply PO6_row; reflexivity.
Qed.

Lemma declares_PO6_rulesF : forall O, declares_PO6 O -> declares_rulesF O.
Proof. intros O H. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))))). Qed.

(** ** The examples of C7, flat *)
Definition mpF_prf : Combination := 'tagged[CtF2 tm_mp, mpF_nm].
Definition p_P1F : Combination := 'tagged[sg cP1, Fk pf_nm (ThmJ sB P1)].
Definition p_P2F : Combination := 'tagged[sg cP2, Fk pf_nm (ThmJ sB r108.P2)].
Definition p_Q1F : Combination :=
  'tagged[sg (sub (Fk cP1 (Fk cP2 Lf)) (extT4 tm_mp (L2 (ThmJ sB P1) (ThmJ sB r108.P2)))), Fk pf_nm (ThmJ sB Q1)].

Lemma mpF_eval : mpF_prf @ (p_P1F '* p_P2F) ==> p_Q1F.
Proof.
  pose proof (gF2_eval tm_mp cP1 (ThmJ sB P1) cP2 (ThmJ sB r108.P2)) as E.
  unfold r108.P2 in *. rewrite T_mp in E by reflexivity.
  unfold mpF_prf. apply tagged_eval, CtF_eval. exact E.
Qed.

Lemma p_Q1F_typed_any : forall O, declares_Pf O -> declares_Sg O -> infer O @ p_Q1F ==> Sm (Pf (ThmJ sB Q1)).
Proof.
  intros O HP HS. unfold p_Q1F.
  apply (tmplF_result O HP HS (Fk cP1 (Fk cP2 Lf)) (L2 (ThmJ sB P1) (ThmJ sB r108.P2))).
  - intros i. destruct i as [|[|j|]|]; cbn [nthP Lo Ro];
      [exact cP1_check4|exact cP2_check4|rewrite !nthP_Lf; reflexivity|reflexivity|reflexivity].
  - unfold r108.P2. apply T_mp. reflexivity.
  - reflexivity.
Qed.

(** ** The proof rules, at any ontology that declares them *)
Theorem proof_rulesF : forall O, declares_PO6 O ->
  (** C1: allTF builds the singleton of Pf (EqJ N f g) from the singletons of f and g *)
  (forall f g, tp O @ 'label[allTF_nm] @r (r85.cN '* (Sg f '* Sg g)) ==> Sm (Sg (Pf (EqJ sN f g)))) /\
  (** C2: sym *)
  (forall s f g, validS s = true ->
     tp O @ 'label[symF_nm] @r Pf (EqJ s f g) ==> Sm (Pf (EqJ s g f))) /\
  (** C3: trans, and its refusal when the middles differ *)
  ((forall s f g h, validS s = true ->
     tp O @ 'label[trF_nm] @r (Pf (EqJ s f g) '* Pf (EqJ s g h)) ==> Sm (Pf (EqJ s f h))) /\
   (forall s f g s2 g2 h, EqJ s2 g2 h <> EqJ s g h ->
     tp O @ 'label[trF_nm] @r (Pf (EqJ s f g) '* Pf (EqJ s2 g2 h)) ==> Lf)) /\
  (** C4: instance (pre-composition with a total map), and its refusal when the sorts differ *)
  ((forall s f g s' M, validS s' = true ->
     tp O @ 'label[preF_nm] @r (Pf (EqJ s f g) '* Pf (TotJ s' M s)) ==> Sm (Pf (EqJ s' (comp f M) (comp g M)))) /\
   (forall s f g s' M s2, s2 <> s ->
     tp O @ 'label[preF_nm] @r (Pf (EqJ s f g) '* Pf (TotJ s' M s2)) ==> Lf)) /\
  (** C5: induction on N, boolean case *)
  ((forall p f b h, validS p = true ->
     tp O @ 'label[indNF_nm] @r (Pf (EqJ p (comp f (at0 zero)) b) '* Pf (EqJ (Fk sN p) (comp f stepNm) (comp h (withI f))))
       ==> Sm (Pf (EqJ (Fk sN p) f (recN b h)))) /\
   (forall p f G H, validS p = true ->
     tp O @ 'label[bcF_nm] @r (Pf (EqJ p (comp f (at0 tt)) G) '* Pf (EqJ p (comp f (at0 ff)) H))
       ==> Sm (Pf (EqJ (Fk sB p) f (bcase G H))))) /\
  (** C6: modus ponens and conjunction, and their refusals *)
  ((forall s p q, validS s = true ->
     tp O @ 'label[mpF_nm] @r (Pf (ThmJ s p) '* Pf (ThmJ s (impP p q))) ==> Sm (Pf (ThmJ s q))) /\
   (forall s p q, validS s = true ->
     tp O @ 'label[andIF_nm] @r (Pf (ThmJ s p) '* Pf (ThmJ s q)) ==> Sm (Pf (ThmJ s (andP p q)))) /\
   (forall s p s' p' q, (s', p') <> (s, p) ->
     tp O @ 'label[mpF_nm] @r (Pf (ThmJ s p) '* Pf (ThmJ s' (impP p' q))) ==> Lf) /\
   (forall s p s' q, s' <> s ->
     tp O @ 'label[andIF_nm] @r (Pf (ThmJ s p) '* Pf (ThmJ s' q)) ==> Lf)) /\
  (** C7: examples: two tagged certificates, and mp applied to P1 and P1 => Q1 *)
  ((infer O @ 'tagged[sg (r99.crt r100.pf_notnot), Fk pf_nm (EqJ sB (comp r100.notB r100.notB) 'I)]
      ==> Sm (Pf (EqJ sB (comp r100.notB r100.notB) 'I)) /\
    infer O @ p_x0 ==> Sm (Pf (EqJ sN 'I r102.plus0N))) /\
   (infer_expression O @ (mpF_prf @ (p_P1F '* p_P2F)) ==> Sm (Pf (ThmJ sB Q1)) /\
    mpF_prf @ (p_P1F '* p_P2F) ==> p_Q1F /\ infer O @ p_Q1F ==> Sm (Pf (ThmJ sB Q1)))) /\
  (** C8: empty types: no proof of the proposition I at B, none of x + 0 = succ x *)
  ((forall v, ~ infer O @ v ==> Sm (Pf (ThmJ sB 'I))) /\
   (forall v, ~ infer O @ v ==> Sm (Pf (EqJ sN r102.plus0N m19.sucp)))).
Proof.
  intros O (HP & HS & Hs & Ht & Hp & Hn & Hb & Ha & Hm & Hall & _).
  refine (conj (allTF_type O Hall) (conj (symF_type O Hs)
    (conj (conj (trF_type O Ht) (transF_mismatch O Ht)) (conj (conj (preF_type O Hp) (instanceF_refusal O Hp))
    (conj (conj (indNF_type O Hn) (bcF_type O Hb))
    (conj (conj (mpF_type O Hm) (conj (andIF_type O Ha) (conj (mpF_refusal O Hm) (andIF_refusal O Ha))))
    (conj _ _))))))).
  - (* C7 *)
    split; [split|].
    + apply (Pf_intro_any O HP HS); [exact notnot_check4|reflexivity].
    + apply (Pf_intro_any O HP HS); [exact cert_x0_check4|reflexivity].
    + assert (H1 : infer O @ p_P1F ==> Sm (Pf (ThmJ sB P1)))
        by (apply (Pf_intro_any O HP HS); [exact cP1_check4|reflexivity]).
      assert (H2 : infer O @ p_P2F ==> Sm (Pf (ThmJ sB r108.P2)))
        by (apply (Pf_intro_any O HP HS); [exact cP2_check4|reflexivity]).
      split; [|split; [exact mpF_eval|exact (p_Q1F_typed_any O HP HS)]].
      eapply ie_fork; [apply ie_stem, (genF2_typed O HS _ _ Hm)|apply ie_stem, pair_typed; [exact H1|exact H2]|].
      exact (mpF_type O Hm sB P1 Q1 eq_refl).
  - (* C8 *)
    split.
    + intros v H. destruct (Thm_sound O HP v sB 'I H) as [_ K].
      pose proof (K ff vals_ff) as Hf. apply I_iff in Hf.
      assert (D : ceq tt ff = false) by (vm_compute; reflexivity). rewrite Hf in D.
      rewrite (proj2 (ceq_iff ff ff) eq_refl) in D. discriminate.
    + intros v H. apply (Pf_logically_sound O HP) in H as [H _]. cbn [holdsJ] in H.
      pose proof (agreeS_trans _ _ _ _ r102.x_eq_x_plus_0 H) as K. apply agreeS_N_agree in K.
      assert (Hz : 'I @ zero ==> zero) by (apply I_iff; reflexivity).
      pose proof (proj1 (K 0 zero) Hz) as Hs'. cbn [department.numeral] in Hs'.
      pose proof (eval_deterministic _ _ Hs' _ (m19.sucp_eval zero)) as E. unfold succ, zero in E. discriminate.
Qed.

Corollary proof_rules_PO6 : ltac:(let T := type of (proof_rulesF proof_ontology6 proof_ontology6_declares) in exact T).
Proof. exact (proof_rulesF proof_ontology6 proof_ontology6_declares). Qed.

(** ** Every rule of the table is a typed program, at any O declaring PO6 *)
Theorem every_ruleF_typed6 : forall O, declares_PO6 O ->
  forall n P p1 p2 J, ruleV4 (tg n) P = RJ p1 p2 J ->
  (p1 = Lf -> tp O @ 'label[rule0F_nm] @r Sg (Fk (tg n) P) ==> Sm (Pf J)) /\
  (p2 = Lf -> forall J1, premOK p1 J1 = true ->
     tp O @ 'label[rule1F_nm] @r (Sg (Fk (tg n) P) '* Pf J1) ==> Sm (Pf J)) /\
  (forall J1 J2, premOK p1 J1 = true -> premOK p2 J2 = true ->
     tp O @ 'label[rule2F_nm] @r (Sg (Fk (tg n) P) '* (Pf J1 '* Pf J2)) ==> Sm (Pf J)).
Proof. intros O H. exact (every_ruleF_typed O (declares_PO6_rulesF O H)). Qed.

Theorem every_ruleF_exact6 : forall O, declares_PO6 O -> forall t P J1 J2,
  tp O @ 'label[rule0F_nm] @r Sg (Fk t P) ==> verdictF (chkH Lf (rnode t P Lf Lf)) /\
  tp O @ 'label[rule1F_nm] @r (Sg (Fk t P) '* Pf J1) ==> verdictF (chkH (L1 J1) (rnode t P (hole 0) Lf)) /\
  tp O @ 'label[rule2F_nm] @r (Sg (Fk t P) '* (Pf J1 '* Pf J2))
    ==> verdictF (chkH (L2 J1 J2) (rnode t P (hole 0) (hole 1))).
Proof. intros O H. exact (every_ruleF_exact O (declares_PO6_rulesF O H)). Qed.

Definition every_ruleF_typed_PO6 := every_ruleF_typed6 proof_ontology6 proof_ontology6_declares.
Definition every_ruleF_exact_PO6 := every_ruleF_exact6 proof_ontology6 proof_ontology6_declares.

From Stdlib Require Import NArith.
Eval vm_compute in [r99.nsize allcF; r99.nsize allTF_elim].

Definition r123_results := (allcF_ok, allcF_eval, allTF_elim_ok, allTF_decl_sound, allTF_eval, allTF_read,
  allTF_type, allTF_refuses, allTF_typed, proof_ontology6_names_distinct, proof_ontology6_sound,
  proof_ontology6_instance, proof_ontology6_declares, mpF_eval, p_Q1F_typed_any, proof_rulesF, proof_rules_PO6,
  every_ruleF_typed6, every_ruleF_exact6, every_ruleF_typed_PO6, every_ruleF_exact_PO6).
Print Assumptions r123_results.
