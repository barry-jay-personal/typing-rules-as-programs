(** * r91 (2026-12-04): the soundness results, parametrised by the ontology.
    Every theorem here is quantified over an arbitrary ontology O.  What O
    must satisfy is stated by four declaration predicates, each saying that
    O declares a name (or a family of names) exactly as the paper does:
      declares_ProofB O : the family ProofB, under name 90, by D_prfB (r87);
      declares_Thm2 O   : Thm2 by D_thm2 (r82);
      declares_PropT O  : PropT by D_prop (r82);
      declares_E O      : the family E, under name 63, by D_E (r72).
    Each is an equivalence: O returns Sm D at the name if and only if D is the
    paper's declaration.  The forward direction is the hypothesis HO (HOt) of
    r87/r83; the backward direction at D := the declaration is HA (HAt, HAp).
    A. type soundness (the companion's tp_sound and evaluation_preserves_typing);
    B. logical soundness of the three kinds of evidence;
    C. typed expressions of evidence type evaluate to evidence that holds;
    D. proof_ontology (r89) satisfies all the hypotheses. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From BigStep Require identifiers lists department.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r63 r64 r65 r66 r67 r71
  r73 r74 r75 r76 r77 r82 r83 r87 r88 r89.
From Reflect Require r1 r4 r72 r85.
Open Scope string_scope.

Local Opaque qP dqP get_l get_r get_s equal chkBP get_par swn_prog trn_prog indBP prsLP mapcpP instOKBP
  newS_prog pu1P pu2P r3P propchk thmchk.

(** ** Declaring as the paper does *)
Definition declares_ProofB (O : Combination) : Prop :=
  forall r D, O @ Fk pB_nm r @r tp O ==> Sm D <-> D = D_prfB r.
Definition declares_Thm2 (O : Combination) : Prop :=
  forall D, O @ thm2_nm @r tp O ==> Sm D <-> D = D_thm2.
Definition declares_PropT (O : Combination) : Prop :=
  forall D, O @ propq_nm @r tp O ==> Sm D <-> D = D_prop.
Definition declares_E (O : Combination) : Prop :=
  forall r D, O @ Fk r72.e_nm r @r tp O ==> Sm D <-> D = r72.D_E r.

(** ** A. Type soundness (the companion's theorems, in our terms) *)
Theorem application_sound : forall O, ontology_sound O -> forall f u w F U R,
  infer O @ f ==> Sm F -> infer O @ u ==> Sm U -> tp O @ F @r U ==> Sm R -> f @ u ==> w ->
  infer O @ w ==> Sm R.
Proof. exact tp_sound. Qed.

Theorem expression_sound : forall O, ontology_sound O -> forall e w T,
  infer_expression O @ e ==> Sm T -> e ==> w -> infer O @ w ==> Sm T.
Proof. intros O HO e w T HT He. exact (proj2 (evaluation_preserves_typing O HO) e w T He HT). Qed.

(** ** B. Logical soundness of the evidence *)
Theorem proofs_logically_sound : forall O, declares_ProofB O ->
  forall v A B N, infer O @ v ==> Sm (ProofB (Fk (Fk A B) N)) -> holdsB N A B.
Proof.
  intros O HP v A B N H.
  destruct (typed_proofB_holds_O O (fun r D H => proj1 (HP r D) H) v A B N H) as [x [X [_ [_ [_ U]]]]].
  exact U.
Qed.

Theorem theorems_logically_sound : forall O, declares_Thm2 O ->
  forall v, infer O @ v ==> Sm Thm2 ->
    exists p sg X, v = 'tagged['K1 (qT (Fk p sg) '* X), thm2_nm] /\ holdsP p sg.
Proof.
  intros O HT v H.
  destruct (typed_thm2_holds_O O (fun D H => proj1 (HT D) H) v H) as [p [sg [X [E [_ [_ U]]]]]].
  exists p, sg, X. split; [exact E|exact U].
Qed.

Theorem E_logically_sound : forall O, declares_E O ->
  forall v f g, infer O @ v ==> Sm (r72.E f g) ->
    forall n w, g @ department.numeral n ==> w -> f @ department.numeral n ==> w.
Proof.
  intros O HE v f g H. destruct (no_junk O v _ H) as [c [F [D [-> [_ [HD HG]]]]]].
  unfold r72.e_name in HD. apply HE in HD. subst D.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [gd [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (r72.e_guard_inv _ _ HG') as [X [f' [g' [-> [Er Hs]]]]].
  cbn [dqT] in Er. rewrite !dqT_qT in Er. injection Er as <- <-. rewrite r72.toN_numeral in Hs.
  exact (r4.seF_sound _ _ _ Hs).
Qed.

(** ** C. Typed expressions of evidence type evaluate to evidence that holds *)
Theorem typed_proofs_are_proofs : forall O, ontology_sound O -> declares_ProofB O ->
  forall e w A B N, infer_expression O @ e ==> Sm (ProofB (Fk (Fk A B) N)) -> e ==> w -> holdsB N A B.
Proof.
  intros O HO HP e w A B N HT He.
  exact (proofs_logically_sound O HP w A B N (expression_sound O HO e w _ HT He)).
Qed.

Theorem typed_theorems_are_theorems : forall O, ontology_sound O -> declares_Thm2 O ->
  forall e w, infer_expression O @ e ==> Sm Thm2 -> e ==> w ->
    exists p sg X, w = 'tagged['K1 (qT (Fk p sg) '* X), thm2_nm] /\ holdsP p sg.
Proof.
  intros O HO HT e w H He.
  exact (theorems_logically_sound O HT w (expression_sound O HO e w _ H He)).
Qed.

Theorem typed_Es_are_agreements : forall O, ontology_sound O -> declares_E O ->
  forall e w f g, infer_expression O @ e ==> Sm (r72.E f g) -> e ==> w ->
    forall n x, g @ department.numeral n ==> x -> f @ department.numeral n ==> x.
Proof.
  intros O HO HE e w f g H He.
  exact (E_logically_sound O HE w f g (expression_sound O HO e w _ H He)).
Qed.

(** ** D. proof_ontology satisfies all the hypotheses *)
Theorem proof_ontology_instance :
  ontology_sound proof_ontology /\ declares_ProofB proof_ontology /\ declares_Thm2 proof_ontology /\
  declares_PropT proof_ontology /\ declares_E proof_ontology.
Proof.
  split; [exact proof_ontology_sound|]. split; [|split; [|split]].
  - intros r D. split; [apply PO_HO|intros ->; apply PO_pB].
  - intros D. split; [apply PO_HOt|intros ->; apply PO_thm2].
  - intros D. split; [|intros ->; apply PO_prop].
    intros H. pose proof (eval_deterministic _ _ H _ PO_prop) as E. injection E as ->. reflexivity.
  - intros r D. split; [|intros ->; apply PO_E].
    intros H. pose proof (eval_deterministic _ _ H _ (PO_E r)) as E. injection E as ->. reflexivity.
Qed.

(** One Print Assumptions on the tuple of the results. *)
Definition r91_results := (application_sound, expression_sound,
  proofs_logically_sound, theorems_logically_sound, E_logically_sound,
  typed_proofs_are_proofs, typed_theorems_are_theorems, typed_Es_are_agreements,
  proof_ontology_instance).
Print Assumptions r91_results.
