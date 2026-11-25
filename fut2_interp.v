(** * Futamura probe 2, part 2: the projections over a language with an abstract type.

    The source language: formulas in one variable [x] of type Bool, whose
    constants are Bool values (tags, of the abstract type Bool).  A formula
    is a tree:

      Lf                 x
      Sm e               not e
      Fk Lf b            the constant b (a Bool value)
      Fk (Sm e1) (Sm e2) e1 and e2

    No formula is a label or a tag, since the right branch of each of its
    forks is a constant or a stem.  The interpreter computes with Bool
    values only through their elimination, [b @ (u '* v)], which is typed
    at Bool:

      not_step2 r e x      = r e x @ (ff '* tt)
      and_step2 r e1 e2 x  = r e1 x @ (r e2 x '* ff)

    so [interp2] contains the tags [tt] and [ff] and is not concrete.
    The typings of the projections at paper_ontology follow from
    [mixe]'s preservation theorem ([tmix_head_types]), given the typing of
    the interpreter on the source and a run of the checker [tmix_chk]. *)

From Stdlib Require Import String List Bool Lia Arith NArith.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing paper_ontology fut_count fut_mix fut_mix_sound3 fut_projections fut_proj_sound fut_tmix fut2_check.
Open Scope string_scope.
Set Default Proof Using "Type".

Local Notation PO := paper_ontology.
Ltac by_runI := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** ** The interpreter *)

Definition not_step2 : Combination := Eval cbv in to_tree
  (star "r" (star "e" (star "x" ((Ref "r" @@ Ref "e" @@ Ref "x") @@ (Val ff ''* Val tt))))).
Definition and_step2 : Combination := Eval cbv in to_tree
  (star "r" (star "e1" (star "e2" (star "x"
    ((Ref "r" @@ Ref "e1" @@ Ref "x") @@ ((Ref "r" @@ Ref "e2" @@ Ref "x") ''* Val ff)))))).

Definition interp2_b : Combination := Eval cbn -[not_step2 and_step2] in to_tree
  (star "r" (star "e"
    (''triage[Val 'I,
              star "e1" (''wait2[Val not_step2, Ref "r", Ref "e1"]),
              star "l" (star "m"
                (''triage[''K @@ Ref "m",
                          star "e1" (''triage[Val 'I,
                                              star "e2" (''S2[''S2[''S2[''S2[''K1 (Val and_step2), ''K1 (Ref "r")], ''K1 (Ref "e1")], ''K1 (Ref "e2")], ''I]),
                                              Val ('K1 ('K1 'I))] @@ Ref "m"),
                          Val ('K1 ('K1 'I))] @@ Ref "l"))]
       @@ Ref "e"))).

Definition interp2 : Combination := Z interp2_b.

Definition fconst (b : Combination) : Combination := Fk Lf b.
Definition fand2 (e1 e2 : Combination) : Combination := Fk (Sm e1) (Sm e2).

(** [(not x and true) and not (x and false)]: the value of [x] negated. *)
Definition src2 : Combination := fand2 (fand2 (fnot vx) (fconst tt)) (fnot (fand2 vx (fconst ff))).
(** [not (not x)]. *)
Definition src2_s : Combination := fnot (fnot vx).

Example interp2_src2_tt : interp2 @ src2 @r tt ==> ff. Proof. by_runI. Qed.
Example interp2_src2_ff : interp2 @ src2 @r ff ==> tt. Proof. by_runI. Qed.

(** ** The interpreter is typed on the source (by computation) *)

Definition P2 : Combination := Eval vm_compute in
  match program_of (infer_expression PO @ (interp2 @ src2)) with Sm P => P | _ => Lf end.
Theorem interp2_src2_typed : infer_expression PO @ (interp2 @ src2) ==> Sm P2. Proof. by_runI. Qed.
Theorem P2_Bool : tp PO @ P2 @r Bool ==> Sm Bool. Proof. by_runI. Qed.

Definition P2s : Combination := Eval vm_compute in
  match program_of (infer_expression PO @ (interp2 @ src2_s)) with Sm P => P | _ => Lf end.
Theorem interp2_src2_s_typed : infer_expression PO @ (interp2 @ src2_s) ==> Sm P2s. Proof. by_runI. Qed.
Theorem P2s_Bool : tp PO @ P2s @r Bool ==> Sm Bool. Proof. by_runI. Qed.

(** ** The projections, typed by the preservation theorem *)

(** First projection, for every program [q] and static input [s]: if the
    specialised program [q @ s] has type [P], and [P # X ==> Sm T], and
    mix rewrites its value within the restriction, then the target has
    type [T] at every input of type [X]. *)
Theorem first_projection_typed : forall q s v t P X T,
  infer_expression PO @ (q @ s) ==> Sm P -> tp PO @ P @r X ==> Sm T ->
  q @ s ==> v -> (exists t', TMIX PO v t') -> mix @ v ==> t ->
  forall x, infer PO @ x ==> Sm X -> infer_expression PO @ (t @ x) ==> Sm T.
Proof.
  intros q s v t P X T HP HT Hv Hm Ht x Hx.
  pose proof (preservation PO paper_ontology_sound _ _ _ Hv HP) as Hvt.
  exact (mix_head_typed PO paper_ontology_sound v t x P X T Hvt Hx HT Hm Ht).
Qed.

(** The compiler and the generator of compilers. *)
Definition compiler2 : Combination := Eval vm_compute in program_of (mix @ (mix 'C interp2)).
Theorem compiler2_eval : mix @ (mix 'C interp2) ==> compiler2. Proof. by_runI. Qed.
Example compiler2_is_composition : compiler2 = mix 'C interp2. Proof. vm_compute; reflexivity. Qed.

Theorem compiler2_spec : forall s t, compiler2 @ s ==> t <-> exists v, interp2 @ s ==> v /\ mix @ v ==> t.
Proof.
  intros s t; rewrite compiler2_is_composition; split; intros H.
  - inv_out H. match goal with H : eval (Fk (Fk _ _) _) _ |- _ =>
      destruct (eval_pair_inv _ _ _ H) as [a [c [Ha [Hc Hw]]]] end.
    inv_out Ha; eauto.
  - destruct H as [v [Hv Ht]]. apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; eassumption.
Qed.

(** [cogen] is that of probe 1: it does not depend on the interpreter. *)
Theorem cogen_interp2 : cogen @ interp2 ==> compiler2.
Proof. apply cogen_spec, compiler2_eval. Qed.

(** The projection equations, for every source. *)
Theorem second_projection2 : forall s t, compiler2 @ s ==> t -> forall d x, interp2 @ s @r d ==> x <-> t @ d ==> x.
Proof.
  intros s t H; destruct (proj1 (compiler2_spec s t) H) as [v [Hv Ht]]; exact (first_projection _ _ _ _ Hv Ht).
Qed.

Theorem third_projection2 : forall c, cogen @ interp2 ==> c -> forall s t, c @ s ==> t ->
  forall d x, interp2 @ s @r d ==> x <-> t @ d ==> x.
Proof.
  intros c H s t Ht. pose proof (eval_deterministic _ _ H _ cogen_interp2) as ->.
  apply second_projection2, Ht.
Qed.

(** The second and third projections, typed: the compiled program has the
    interpreter's type at every input type. *)
Theorem second_projection2_typed : forall s v t P X T,
  infer_expression PO @ (interp2 @ s) ==> Sm P -> tp PO @ P @r X ==> Sm T ->
  interp2 @ s ==> v -> (exists t', TMIX PO v t') -> compiler2 @ s ==> t ->
  forall x, infer PO @ x ==> Sm X -> infer_expression PO @ (t @ x) ==> Sm T.
Proof.
  intros s v t P X T HP HT Hv Hm Ht.
  destruct (proj1 (compiler2_spec s t) Ht) as [v' [Hv' Hmix]].
  pose proof (eval_deterministic _ _ Hv _ Hv') as <-.
  exact (first_projection_typed interp2 s v t P X T HP HT Hv Hm Hmix).
Qed.

Theorem third_projection2_typed : forall c s v t P X T,
  infer_expression PO @ (interp2 @ s) ==> Sm P -> tp PO @ P @r X ==> Sm T ->
  interp2 @ s ==> v -> (exists t', TMIX PO v t') -> cogen @ interp2 ==> c -> c @ s ==> t ->
  forall x, infer PO @ x ==> Sm X -> infer_expression PO @ (t @ x) ==> Sm T.
Proof.
  intros c s v t P X T HP HT Hv Hm Hc Ht.
  pose proof (eval_deterministic _ _ Hc _ cogen_interp2) as ->.
  exact (second_projection2_typed s v t P X T HP HT Hv Hm Ht).
Qed.

(** ** The examples *)

Definition spec2 : Combination := Eval vm_compute in program_of (interp2 @ src2).
Theorem spec2_eval : interp2 @ src2 ==> spec2. Proof. by_runI. Qed.

Definition target2 : Combination := Eval vm_compute in
  match tmix_chk PO (runp 40) 400 spec2 with Some t => t | None => Lf end.
(** The checker: mix's run on [spec2] stays within the restriction. *)
Theorem spec2_tmix : TMIX PO spec2 target2.
Proof. apply (tmix_chk_sound PO (runp 40) (runp_sound 40) 400). vm_compute; reflexivity. Qed.
Theorem target2_eval : mix @ spec2 ==> target2.
Proof. apply mix_complete, (TMIX_MIX PO), spec2_tmix. Qed.

(** The three projections on [src2], typed at Bool by the theorem. *)
Theorem target2_typed : forall x, infer PO @ x ==> Sm Bool -> infer_expression PO @ (target2 @ x) ==> Sm Bool.
Proof.
  exact (first_projection_typed interp2 src2 spec2 target2 P2 Bool Bool interp2_src2_typed P2_Bool
           spec2_eval (ex_intro _ _ spec2_tmix) target2_eval).
Qed.

Theorem compiled2_typed : forall t, compiler2 @ src2 ==> t ->
  forall x, infer PO @ x ==> Sm Bool -> infer_expression PO @ (t @ x) ==> Sm Bool.
Proof.
  intros t Ht. exact (second_projection2_typed src2 spec2 t P2 Bool Bool interp2_src2_typed P2_Bool
                        spec2_eval (ex_intro _ _ spec2_tmix) Ht).
Qed.

Theorem generated2_typed : forall c t, cogen @ interp2 ==> c -> c @ src2 ==> t ->
  forall x, infer PO @ x ==> Sm Bool -> infer_expression PO @ (t @ x) ==> Sm Bool.
Proof.
  intros c t Hc Ht. exact (third_projection2_typed c src2 spec2 t P2 Bool Bool interp2_src2_typed P2_Bool
                             spec2_eval (ex_intro _ _ spec2_tmix) Hc Ht).
Qed.

(** By evaluation: the compiler and the generated compiler produce the target. *)
Theorem compiler2_src2 : compiler2 @ src2 ==> target2.
Proof. apply compiler2_spec; exists spec2; split; [exact spec2_eval|exact target2_eval]. Qed.
Theorem cogen2_src2 : (cogen @ interp2) @r src2 ==> target2.
Proof. eapply eval_appl; [exact cogen_interp2|exact compiler2_src2]. Qed.

Example target2_tt : target2 @ tt ==> ff. Proof. by_runI. Qed.
Example target2_ff : target2 @ ff ==> tt. Proof. by_runI. Qed.
Example target2_differs : target2 <> spec2. Proof. vm_compute; discriminate. Qed.

(** ** Measurements *)

Compute (tree_size spec2, tree_size target2).
Compute (steps_of (spec2 @ tt), steps_of (target2 @ tt)).
Compute (steps_of (mix @ spec2)).
