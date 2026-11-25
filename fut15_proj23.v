(** * Futamura probe 15, part C: the second and third projections, typed.

    For every optimiser [o : Optimise], the specialiser is applied to
    itself at the types of the compiler and of the compiler generator,
    given by the constructors [MS = mk_fun Src (Bool --> Bool)] and
    [M3 = mk_fun IT (Src --> (Bool --> Bool))], where [IT] is the type of
    the interpreter and [Src] that of the source:

      compiler = spec o MS (spec o MB) interp2        : Src --> (Bool --> Bool)
      cogen    = spec o M3 (spec o MS) (spec o MB)    : IT --> (Src --> (Bool --> Bool))

    The typings use only the type of [o].  Each value has its type, and,
    for an optimiser [o], the compiler applied to a source gives a target
    that computes as the interpreter on that source.  (Every member of
    Optimise holds the type application of the ontology, so the compiler,
    which holds the optimiser, is large; it is not computed here.) *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions fut_mix fut7_opt fut9_typed
  fut2_interp fut3_types fut11_walk fut11_ontology fut11_opt fut11_cwalk fut11_csound2 fut11_copt.
From BigStep Require Import fut15_spec fut15_proj1.
Set Default Proof Using "Type".

Local Notation OP := optimise_ontology.
Ltac by_run15 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Definition MS : Combination := mk_fun Src (Fun Bool Bool).
Definition M3 : Combination := mk_fun IT (Fun Src (Fun Bool Bool)).

Definition compiler_e (o : Combination) : Combination := Fk (typed_spec @ o @r MS) (typed_spec @ o @r MB) @r interp2.
Definition cogen_e (o : Combination) : Combination := Fk (Fk (typed_spec @ o @r M3) (typed_spec @ o @r MS)) (typed_spec @ o @r MB).

Section Typed.
Variable o : Combination.
Hypothesis Ho : infer OP @ o ==> Sm Optimise.

Ltac typed_spec_o := eapply ie_fork; [eapply ie_fork; [apply ie_stem, infer_typed_spec|apply ie_stem, Ho|by_run15]|apply ie_stem; by_run15|by_run15].

Theorem first_projection_typed_any : infer_expression OP @ (typed_spec @ o @r MB @r interp2 @r src2) ==> Sm (Fun Bool Bool).
Proof using Ho.
  eapply ie_fork; [eapply ie_fork; [typed_spec_o|apply ie_stem; by_run15|by_run15]|apply ie_stem, infer_src2|by_run15].
Qed.

Theorem second_projection_typed : infer_expression OP @ compiler_e o ==> Sm (Fun Src (Fun Bool Bool)).
Proof using Ho.
  unfold compiler_e. eapply ie_fork; [eapply ie_fork; [typed_spec_o|typed_spec_o|by_run15]|apply ie_stem; by_run15|by_run15].
Qed.

Theorem third_projection_typed : infer_expression OP @ cogen_e o ==> Sm (Fun IT (Fun Src (Fun Bool Bool))).
Proof using Ho.
  unfold cogen_e. eapply ie_fork; [eapply ie_fork; [typed_spec_o|typed_spec_o|by_run15]|typed_spec_o|by_run15].
Qed.

Theorem second_projection : forall c, compiler_e o ==> c -> infer OP @ c ==> Sm (Fun Src (Fun Bool Bool)).
Proof using Ho.
  intros c Hc; exact (proj2 (evaluation_preserves_typing OP optimise_ontology_sound) _ _ _ Hc second_projection_typed).
Qed.

Theorem third_projection : forall g, cogen_e o ==> g -> infer OP @ g ==> Sm (Fun IT (Fun Src (Fun Bool Bool))).
Proof using Ho.
  intros g Hg; exact (proj2 (evaluation_preserves_typing OP optimise_ontology_sound) _ _ _ Hg third_projection_typed).
Qed.
End Typed.

(** ** The equations, for an optimiser *)

Lemma apr_inv : forall q e21 e22 v, Fk (Sm q) (Fk e21 e22) ==> v -> exists p, Fk e21 e22 ==> p /\ q @ p ==> v.
Proof. intros q e21 e22 v H; inv_out H; eauto. Qed.

Lemma compiler_e_inv : forall o c, compiler_e o ==> c ->
  exists p1, typed_spec @ o @r MB ==> p1 /\ typed_spec @ o @r MS @r p1 @r interp2 ==> c.
Proof.
  intros o c H; unfold compiler_e in H.
  destruct (appl_inv _ _ _ _ H) as [f [Hf H1]].
  destruct (appl_inv _ _ _ _ Hf) as [q1 [Hq1 H2]].
  destruct (apr_inv _ _ _ _ H2) as [p1 [Hp1 H3]].
  exists p1; split; [exact Hp1|]. eapply eval_appl; [eapply eval_appl; [exact Hq1|exact H3]|exact H1].
Qed.

Lemma partial2 : forall e11 e12 p x y w, Fk e11 e12 ==> p -> p @ x @r y ==> w -> Fk e11 e12 @r x @r y ==> w.
Proof.
  intros e11 e12 p x y w He H. destruct (appl_inv _ _ _ _ H) as [g [Hg H1]].
  eapply eval_appl; [eapply eval_appl; [exact He|exact Hg]|exact H1].
Qed.

(** The compiler, applied to a source, gives a target that computes as
    the interpreter on that source. *)
Theorem compiler_correct : forall o c s t d v, optimiser o -> compiler_e o ==> c -> c @ s ==> t ->
  (t @ d ==> v <-> interp2 @ s @r d ==> v).
Proof.
  intros o c s t d v Ho Hc Ht. destruct (compiler_e_inv _ _ Hc) as [p1 [Hp1 Hc']].
  apply (proj1 (typed_spec_correct o Src (Fun Bool Bool) p1 interp2 c s t Ho Hc')) in Ht.
  exact (typed_spec_correct o Bool Bool interp2 s t d v Ho (partial2 _ _ _ _ _ _ Hp1 Ht)).
Qed.

(** The compiler generator, applied to an interpreter, gives a compiler:
    its targets compute as the interpreter on their sources. *)
Theorem cogen_correct : forall o g I c s t d v, optimiser o -> cogen_e o ==> g -> g @ I ==> c ->
  c @ s ==> t -> (t @ d ==> v <-> I @ s @r d ==> v).
Proof.
  intros o g I c s t d v Ho Hg HI Ht. unfold cogen_e in Hg.
  destruct (appl_inv _ _ _ _ Hg) as [f [Hf H1]].
  destruct (apr_inv _ _ _ _ H1) as [pB [HpB H2]].
  destruct (appl_inv _ _ _ _ Hf) as [qA [HqA H3]].
  destruct (apr_inv _ _ _ _ H3) as [pS [HpS H4]].
  assert (HgA : typed_spec @ o @r M3 @r pS @r pB ==> g)
    by (eapply eval_appl; [eapply eval_appl; [exact HqA|exact H4]|exact H2]).
  apply (proj1 (typed_spec_correct o IT (Fun Src (Fun Bool Bool)) pS pB g I c Ho HgA)) in HI.
  pose proof (partial2 _ _ _ _ _ _ HpS HI) as HcS.
  apply (proj1 (typed_spec_correct o Src (Fun Bool Bool) pB I c s t Ho HcS)) in Ht.
  exact (typed_spec_correct o Bool Bool I s t d v Ho (partial2 _ _ _ _ _ _ HpB Ht)).
Qed.
