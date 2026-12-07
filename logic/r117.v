(** * r117 (2026-12-04): proof_ontology5 = proof_ontology4 plus the three rule generators.
    Pf4 (106), sym4 .. mp4 (107-113), allT4 (114), rule0 (115), rule1 (116), rule2 (117).
    declares_PO5 extends declares_PO4 by the three rows; proof_rules carries over;
    every_rule_typed: every rule of the table is a typed program at any ontology
    declaring PO5. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From BigStep Require identifiers lists department.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Meta Require m19.
From Reflect Require r85 r89 r91.
From Reflect Require Import r1 r92 r97 r98 r101 r103 r104 r108 r109 r110 r111 r112 r113 r114 r115 r116.
Open Scope string_scope.

Local Opaque qP dqP get_l get_r get_s equal get_par chkSF4 chkHF extQ4_1 subQF.

Definition rows_PO5 : list (Combination * Combination) :=
  [(sym4_nm, D_sym4); (tr4_nm, D_tr4); (pre4_nm, D_pre4); (indN4_nm, D_indN4);
   (bc4_nm, D_bc4); (andI4_nm, D_andI4); (mp4_nm, D_mp4); (allT4_nm, D_allT4);
   (rule0_nm, D_rule0); (rule1_nm, D_rule1); (rule2_nm, D_rule2)].
Lemma rows_PO5_extends : rows_PO5 = List.app rows_PO4 [(rule0_nm, D_rule0); (rule1_nm, D_rule1); (rule2_nm, D_rule2)].
Proof. reflexivity. Qed.
Definition proof_ontology5 : Combination := alt pf4_entry (rows rows_PO5).
Local Notation PO5 := proof_ontology5.

Theorem proof_ontology5_names_distinct : NoDup [pf4_nm; sym4_nm; tr4_nm; pre4_nm; indN4_nm; bc4_nm;
  andI4_nm; mp4_nm; allT4_nm; rule0_nm; rule1_nm; rule2_nm].
Proof.
  repeat constructor; cbn [In]; intro H;
  repeat (destruct H as [H|H]; [discriminate H|]); exact H.
Qed.

Lemma rows_PO5_stem : forall n D, In (n, D) rows_PO5 -> exists k, n = Nat.iter k Sm Lf.
Proof.
  intros n D H. unfold rows_PO5 in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as <- _; eexists; reflexivity|]); contradiction.
Qed.

Lemma rows5_partial : forall n, exists p, rows rows_PO5 @ n ==> p.
Proof.
  intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_PO5 n Lf)) as [p [Hp _]]. eexists; exact Hp.
Qed.

Lemma PO5_Pf : forall r, PO5 @ Fk pf4_nm r @r tp PO5 ==> Sm (D_Pf4 r).
Proof. intros r. unfold proof_ontology5. apply alt_some; [apply pf4_entry_hit|apply rows5_partial]. Qed.

Lemma PO5_row : forall n D, lookup rows_PO5 n = Some D -> PO5 @ n @r tp PO5 ==> Sm D.
Proof.
  intros n D H. destruct (rows_PO5_stem n D (r89.lookup_In _ _ _ H)) as [k ->].
  unfold proof_ontology5. apply alt_none; [apply pf4_entry_miss; destruct k; reflexivity|].
  pose proof (rows_spec rows_PO5 (Nat.iter k Sm Lf) (tp PO5)) as Rr. rewrite H in Rr. exact Rr.
Qed.

Lemma PO5_inv : forall n D, PO5 @ n @r tp PO5 ==> Sm D ->
  (exists r, n = Fk pf4_nm r /\ D = D_Pf4 r) \/ lookup rows_PO5 n = Some D.
Proof.
  intros n D H; unfold proof_ontology5 in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - inversion E; subst; left; eapply pf4_entry_inv; exact H1.
  - right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_PO5 n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Lemma PO5_HP : forall r D, PO5 @ Fk pf4_nm r @r tp PO5 ==> Sm D -> D = D_Pf4 r.
Proof. intros r D H. pose proof (eval_deterministic _ _ H _ (PO5_Pf r)) as E. injection E as ->. reflexivity. Qed.

(** ** Soundness *)
Theorem proof_ontology5_sound : ontology_sound proof_ontology5.
Proof.
  intros n D H. destruct (PO5_inv n D H) as [[r [-> ->]]|HL]; [apply pf4_decl_sound|].
  destruct (generators4_sound PO5 PO5_HP PO5_Pf) as (Gs & Gt & Gp & Gn & Gb & Ga & Gm).
  destruct (rules_sound PO5 PO5_HP PO5_Pf) as (R0 & R1 & R2).
  apply r89.lookup_In in HL. unfold rows_PO5 in HL. cbn [In] in HL.
  repeat (destruct HL as [HL|HL]; [injection HL as <- <-|]); [..|contradiction].
  - exact Gs.
  - exact Gt.
  - exact Gp.
  - exact Gn.
  - exact Gb.
  - exact Ga.
  - exact Gm.
  - apply allT4_decl_sound.
  - exact R0.
  - exact R1.
  - exact R2.
Qed.

Theorem proof_ontology5_logically_sound : forall v J, infer PO5 @ v ==> Sm (Pf4 J) -> holdsJ J /\ validJ J = true.
Proof. intros v J H. destruct (Pf4_holds_O PO5 PO5_HP v J H) as [_ [_ [_ [_ [_ U]]]]]. exact U. Qed.

Theorem proof_ontology5_instance : ontology_sound proof_ontology5 /\ declares_Pf4 proof_ontology5.
Proof.
  split; [exact proof_ontology5_sound|].
  intros r D. split; [apply PO5_HP|intros ->; apply PO5_Pf].
Qed.

(** ** What an ontology must declare *)
Definition declares_PO5 (O : Combination) : Prop :=
  declares_PO4 O /\
  O @ rule0_nm @r tp O ==> Sm D_rule0 /\ O @ rule1_nm @r tp O ==> Sm D_rule1 /\ O @ rule2_nm @r tp O ==> Sm D_rule2.

Lemma declares_PO5_PO4 : forall O, declares_PO5 O -> declares_PO4 O.
Proof. intros O H. exact (proj1 H). Qed.

Theorem proof_ontology5_declares : declares_PO5 proof_ontology5.
Proof.
  split; [|split; [|split]]; try (apply PO5_row; reflexivity).
  split; [exact (proj2 proof_ontology5_instance)|].
  repeat split; apply PO5_row; reflexivity.
Qed.

(** ** proof_rules, carried to PO5 *)
Corollary proof_rules_PO5 : ltac:(let T := type of (proof_rules proof_ontology5
  (declares_PO5_PO4 _ proof_ontology5_declares)) in exact T).
Proof. exact (proof_rules proof_ontology5 (declares_PO5_PO4 _ proof_ontology5_declares)). Qed.

(** ** Every rule of the table is a typed program *)
Theorem every_rule_typed : forall O, declares_PO5 O ->
  forall n P p1 p2 J, ruleV4 (tg n) P = RJ p1 p2 J ->
  (** no premise *)
  (p1 = Lf -> tp O @ 'label[rule0_nm] @r qT (Fk (tg n) P) ==> Sm (Pf4 J)) /\
  (** one premise *)
  (p2 = Lf -> forall J1, premOK p1 J1 = true ->
     tp O @ 'label[rule1_nm] @r (qT (Fk (tg n) P) '* Pf4 J1) ==> Sm (Pf4 J)) /\
  (** two premises *)
  (forall J1 J2, premOK p1 J1 = true -> premOK p2 J2 = true ->
     tp O @ 'label[rule2_nm] @r (qT (Fk (tg n) P) '* (Pf4 J1 '* Pf4 J2)) ==> Sm (Pf4 J)).
Proof.
  intros O (_ & H0 & H1 & H2) n P p1 p2 J E. split; [|split].
  - intros E1. pose proof (rule_arity _ _ _ _ _ E E1) as E2. subst p1 p2. exact (rule0_type O H0 _ _ _ E).
  - intros E2 J1 K1. subst p2. exact (rule1_type O H1 _ _ _ _ _ E K1).
  - intros J1 J2 K1 K2. exact (rule2_type O H2 _ _ _ _ _ _ _ E K1 K2).
Qed.

(** ... and its type is exactly the checker's verdict: no type when the checker refuses *)
Theorem every_rule_exact : forall O, declares_PO5 O -> forall t P J1 J2,
  tp O @ 'label[rule0_nm] @r qT (Fk t P) ==> verdict (chkH Lf (rnode t P Lf Lf)) /\
  tp O @ 'label[rule1_nm] @r (qT (Fk t P) '* Pf4 J1) ==> verdict (chkH (L1 J1) (rnode t P (hole 0) Lf)) /\
  tp O @ 'label[rule2_nm] @r (qT (Fk t P) '* (Pf4 J1 '* Pf4 J2))
    ==> verdict (chkH (L2 J1 J2) (rnode t P (hole 0) (hole 1))).
Proof.
  intros O (_ & H0 & H1 & H2) t P J1 J2.
  exact (conj (rule0_exact O H0 t P) (conj (rule1_exact O H1 t P J1) (rule2_exact O H2 t P J1 J2))).
Qed.

Definition every_rule_typed_PO5 := every_rule_typed proof_ontology5 proof_ontology5_declares.

Definition r117_results := (proof_ontology5_sound, proof_ontology5_names_distinct, proof_ontology5_logically_sound,
  proof_ontology5_instance, proof_ontology5_declares, declares_PO5_PO4, proof_rules_PO5, every_rule_typed,
  every_rule_exact).
Print Assumptions r117_results.
