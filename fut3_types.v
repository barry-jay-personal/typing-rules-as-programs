(** * Futamura probe 3, part 3: the interpreter is typed on every formula.

    [interp2_typed]: for every formula [s],

      interp2 @ s :: P s     and     P s # Bool ==> Sm Bool

    at paper_ontology.  Probe 2 obtained this by computation on one
    source; here it is proved by induction on formulas.

    Type application on these types follows evaluation on the values,
    rule for rule: the types differ from the values only in that the tags
    tt and ff become the label Bool, and the interpreter never inspects
    them.  So the typing is proved by "evaluating at the type level"
    with the forward lemmas of type application ([tpev]), using
    computation only for closed type applications, and the induction
    hypothesis wherever the interpreter's type meets a subformula's
    type. *)

From Stdlib Require Import String List Bool Lia Arith NArith.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing paper_ontology specialise_rt fut_count fut_mix fut_mix_sound3 fut_projections fut_proj_sound fut_tmix fut2_check fut2_interp fut3_values.
Open Scope string_scope.
Set Default Proof Using "Type".

Local Notation PO := paper_ontology.
Ltac by_run3 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** ** Type application, evaluated by its forward lemmas *)

(** Partial type applications [tp O @ F] exist, by the shape of [F]. *)
Ltac tpp := first
  [ eassumption
  | (apply (runp_sound 40); vm_compute; reflexivity)
  | (eapply tp_head_ord; [reflexivity | apply ord_leaf])
  | (eapply tp_head_ord; [reflexivity | apply ord_fork, fk_K1])
  | (match goal with |- tp ?O @ Sm ?G ==> _ =>
       let p := fresh "p" in let Hp := fresh "Hp" in
       destruct (stem_cl_partial G) as [p Hp]; apply tp_stem_head; exact Hp end)
  | (match goal with |- tp ?O @ 'S2[?G, ?Y] ==> _ =>
       let p1 := fresh "p" in let p2 := fresh "p" in
       let H1 := fresh "Hp" in let H2 := fresh "Hp" in
       let q := fresh "q" in let Hq := fresh "Hq" in
       assert (H1 : exists p, tp O @ G ==> p) by (eexists; tpp);
       assert (H2 : exists p, tp O @ Y ==> p) by (eexists; tpp);
       destruct H1 as [p1 H1]; destruct H2 as [p2 H2];
       destruct (s_cl_partial3 (tp O) G Y p1 p2 H1 H2) as [q Hq];
       eapply tp_head_ord; [reflexivity | apply ord_fork, fk_S2; exact Hq] end)
  | (match goal with |- tp ?O @ 'triage[?F0, ?F1, ?Y] ==> _ =>
       let p1 := fresh "p" in let p2 := fresh "p" in
       let H1 := fresh "Hp" in let H2 := fresh "Hp" in
       let q := fresh "q" in let Hq := fresh "Hq" in
       assert (H1 : exists p, tp O @ F1 ==> p) by (eexists; tpp);
       assert (H2 : exists p, tp O @ Y ==> p) by (eexists; tpp);
       destruct H1 as [p1 H1]; destruct H2 as [p2 H2];
       destruct (tri_cl_partial (tp O) F0 F1 Y p1 p2 H1 H2) as [q Hq];
       eapply tp_head_ord; [reflexivity | apply ord_fork, fk_tri; [reflexivity | exact Hq]] end) ].

Lemma label_of_stem_right : forall u w, label_of (Fk u (Sm w)) = None.
Proof. intros u w; destruct u as [|[|[| |]|]|]; reflexivity. Qed.
Ltac lab := first [reflexivity | apply label_of_stem_right].

Ltac tpev := first
  [ eassumption
  | apply tp_K1_fwd
  | apply tp_leaf_fwd
  | (apply tp_stem; reflexivity)
  | (eapply tp_S2_fwd; [lab | tpev | tpev | tpev])
  | (eapply tp_tri_leaf_g; [reflexivity | tpp | tpp])
  | (eapply tp_tri_stem_g; [reflexivity | tpev | tpp])
  | (eapply tp_tri_fork_g; [reflexivity | lab | tpp | tpev | tpev]) ].

(** ** Type application at a fixpoint *)

Theorem tp_Z_fwd : forall O F U G R, tp O @ F @r Z F ==> Sm G -> tp O @ G @r U ==> Sm R ->
  tp O @ Z F @r U ==> Sm R.
Proof. intros O F U G R H1 H2; unfold Z, wait1, self_apply; tpev. Qed.

(** ** The types *)

Definition tyof (v : Combination) : Combination := match program_of (infer PO @ v) with Sm T => T | _ => Lf end.
Definition IT : Combination := Eval vm_compute in tyof interp2.
Definition IB : Combination := Eval vm_compute in tyof interp2_b.
Definition NS : Combination := Eval vm_compute in tyof not_step2.
Definition AS : Combination := Eval vm_compute in tyof and_step2.
Definition BBt : Combination := Bool '* Bool.

Lemma infer_interp2 : infer PO @ interp2 ==> Sm IT. Proof. by_run3. Qed.
Lemma IT_Z : IT = Z IB. Proof. vm_compute; reflexivity. Qed.

Definition Qt : Combination := Eval vm_compute in
  match program_of (tp PO @ IB @r IT) with Sm T => T | _ => Lf end.
Definition QF1 : Combination := Eval vm_compute in match Qt with Fk (Fk _ b) _ => b | _ => Lf end.
Definition QF2 : Combination := Eval vm_compute in match Qt with Fk (Fk _ _) c => c | _ => Lf end.
Lemma IB_IT : tp PO @ IB @r IT ==> Sm Qt. Proof. by_run3. Qed.
Lemma Qt_eq : Qt = 'triage['I, QF1, QF2]. Proof. vm_compute; reflexivity. Qed.

(** The type of a formula: its constants become Bool. *)
Fixpoint E (s : Combination) : Combination :=
  match s with
  | Lf => Lf
  | Sm e => Sm (E e)
  | Fk Lf b => 'K1 Bool
  | Fk (Sm e1) (Sm e2) => Fk (Sm (E e1)) (Sm (E e2))
  | _ => Lf
  end.

Lemma infer_tt : infer PO @ tt ==> Sm Bool. Proof. by_run3. Qed.
Lemma infer_ff : infer PO @ ff ==> Sm Bool. Proof. by_run3. Qed.

Lemma tag_of_stem_right : forall u w, tag_of (Fk u (Sm w)) = None.
Proof. intros u w; destruct u as [|[|?|[|?|? ?] ?]|? ?]; reflexivity. Qed.

Lemma label_pair_stem_right : forall u w, label_pair u (Sm w) = false.
Proof. intros u w; destruct u as [|[|[| |]|]|]; reflexivity. Qed.

Theorem infer_formula : forall s, formula s -> infer PO @ s ==> Sm (E s).
Proof.
  induction 1 as [|e He IH|b Hb|e1 e2 He1 IH1 He2 IH2].
  - apply infer_leaf.
  - apply infer_stem, IH.
  - apply infer_fork; [reflexivity|apply infer_leaf| |reflexivity].
    destruct Hb as [-> | ->]; [exact infer_tt|exact infer_ff].
  - apply infer_fork; [apply tag_of_stem_right|apply infer_stem, IH1|apply infer_stem, IH2|apply label_pair_stem_right].
Qed.

(** The type of the interpreter on a formula: the value [V s] with its
    tags replaced by Bool. *)
Definition P (s : Combination) : Combination :=
  match s with
  | Lf => 'I
  | Sm e => 'wait2[NS, IT, E e]
  | Fk Lf b => 'K1 Bool
  | Fk (Sm e1) (Sm e2) => 'S2['S2['S2['S2['K1 AS, 'K1 IT], 'K1 (E e1)], 'K1 (E e2)], 'I]
  | _ => Lf
  end.

Lemma P_fork : forall s, formula s -> exists a b, P s = Fk a b.
Proof. intros s H; destruct H; cbn; eauto. Qed.

(** ** The interpreter's type applied to a formula's type *)

Lemma Q_app : forall s, formula s -> tp PO @ Qt @r E s ==> Sm (P s).
Proof.
  intros s H; destruct H as [|e He|b Hb|e1 e2 He1 He2].
  - by_run3.
  - assert (H : exists R, tp PO @ Qt @r E (fnot e) ==> Sm R /\ R = P (fnot e)).
    { eexists; split; [rewrite Qt_eq; cbn [E fnot]; unfold QF1, QF2; tpev|vm_compute; reflexivity]. }
    destruct H as [R [HR ->]]; exact HR.
  - by_run3.
  - assert (H : exists R, tp PO @ Qt @r E (fand2 e1 e2) ==> Sm R /\ R = P (fand2 e1 e2)).
    { eexists; split; [rewrite Qt_eq; cbn [E fand2]; unfold QF1, QF2; tpev|vm_compute; reflexivity]. }
    destruct H as [R [HR ->]]; exact HR.
Qed.

Theorem IT_app : forall s, formula s -> tp PO @ IT @r E s ==> Sm (P s).
Proof.
  intros s Hs; rewrite IT_Z; eapply tp_Z_fwd; [rewrite <- IT_Z; exact IB_IT|exact (Q_app s Hs)].
Qed.

(** ** The interpreter's type on a formula, applied to Bool *)

(** The types of the step programs applied to the interpreter. *)
Definition N1T : Combination := 'S2['S2['K1 Lf, 'S2['K1 Lf, IT]], 'K1 ('K1 BBt)].
Definition A1T : Combination :=
  'S2['S2['K1 Lf, 'S2['K1 Lf, 'S2['K1 'K, 'S2['K1 Lf, 'S2['K1 Lf, IT]]]]],
      'K1 ('S2['S2['K1 Lf, 'S2['K1 Lf, 'S2['K1 ('S1 ('K1 Lf)), 'S2['K1 ('S1 ('K1 Lf)),
                 'S2['K1 ('S1 ('K1 ('S1 'I))), 'S2['K1 ('S1 ('K1 'K)), IT]]]]]],
               'K1 ('K1 ('K1 Bool))])].

Lemma NS_IT : tp PO @ NS @r IT ==> Sm N1T. Proof. by_run3. Qed.
Lemma AS_IT : tp PO @ AS @r IT ==> Sm A1T. Proof. by_run3. Qed.
Lemma Bool_BBt : tp PO @ Bool @r BBt ==> Sm Bool. Proof. by_run3. Qed.

Local Opaque IT NS AS Bool.

Theorem P_Bool : forall s, formula s -> tp PO @ P s @r Bool ==> Sm Bool.
Proof.
  pose proof NS_IT as H1; pose proof AS_IT as H2; pose proof Bool_BBt as H3.
  induction 1 as [|e He IH|b Hb|e1 e2 He1 IH1 He2 IH2].
  - apply app_I.
  - pose proof (IT_app e He) as HA; destruct (P_fork e He) as [a [b Hab]]; rewrite Hab in HA, IH.
    cbn [P fnot]; unfold N1T, BBt in *; tpev.
  - apply tp_K1_fwd.
  - pose proof (IT_app e1 He1) as HA1; destruct (P_fork e1 He1) as [a1 [b1 Hab1]]; rewrite Hab1 in HA1, IH1.
    pose proof (IT_app e2 He2) as HA2; destruct (P_fork e2 He2) as [a2 [b2 Hab2]]; rewrite Hab2 in HA2, IH2.
    cbn [P fand2]; unfold A1T, BBt in *; tpev.
Qed.

(** Item 1: the interpreter is typed on every formula, at the predicted type. *)
Theorem interp2_typed : forall s, formula s ->
  infer_expression PO @ (interp2 @ s) ==> Sm (P s) /\ tp PO @ P s @r Bool ==> Sm Bool.
Proof.
  intros s Hs; split; [|exact (P_Bool s Hs)].
  eapply ie_fork; [apply ie_stem, infer_interp2|apply ie_stem, infer_formula, Hs|exact (IT_app s Hs)].
Qed.

(** The example of probe 2 is an instance. *)
Example P_src2 : P src2 = P2. Proof. vm_compute; reflexivity. Qed.
