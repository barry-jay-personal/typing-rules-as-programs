(** * Futamura probe 3, part 1: the interpreter on every formula, symbolically.

    The source formulas of probe 2, as a predicate on trees:

      formula Lf                          x
      formula e -> formula (Sm e)         not e
      b = tt or b = ff -> formula (Fk Lf b)   the constant b
      formula e1 -> formula e2 -> formula (Fk (Sm e1) (Sm e2))   e1 and e2

    [interp2 @ s] does one triage on [s] and stores the recursive calls,
    so its value [V s] is given by a match on the top of [s]
    ([interp2_V]).  The step programs, applied to their arguments,
    evaluate the stored recursive calls eagerly; their values are given
    by templates in the values of those calls ([not_step2_app],
    [and_step2_app1], [and_step2_app2]). *)

From Stdlib Require Import String List Bool Lia Arith NArith.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing paper_ontology fut_count fut_mix fut_mix_sound3 fut_projections fut_proj_sound fut_tmix fut2_check fut2_interp.
Open Scope string_scope.
Set Default Proof Using "Type".

Local Notation PO := paper_ontology.
Ltac by_run3 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** ** The formulas *)

Inductive formula : Combination -> Prop :=
| F_var : formula vx
| F_not : forall e, formula e -> formula (fnot e)
| F_const : forall b, b = tt \/ b = ff -> formula (fconst b)
| F_and : forall e1 e2, formula e1 -> formula e2 -> formula (fand2 e1 e2).

Lemma src2_formula : formula src2.
Proof. unfold src2; repeat first [apply F_and | apply F_not | apply F_var | apply F_const; auto]. Qed.

(** ** The value of the interpreter on a formula *)

Definition V (s : Combination) : Combination :=
  match s with
  | Lf => 'I
  | Sm e => 'wait2[not_step2, interp2, e]
  | Fk Lf b => 'K1 b
  | Fk (Sm e1) (Sm e2) => 'S2['S2['S2['S2['K1 and_step2, 'K1 interp2], 'K1 e1], 'K1 e2], 'I]
  | _ => Lf
  end.

Definition Qv : Combination := Eval vm_compute in program_of (interp2_b @ interp2).
Lemma interp2_b_Qv : interp2_b @ interp2 ==> Qv. Proof. by_run3. Qed.

Local Opaque not_step2 and_step2 interp2.

Lemma Qv_app : forall s, formula s -> Qv @ s ==> V s.
Proof.
  intros s H; destruct H as [|e _|b _|e1 e2 _ _]; unfold Qv, V, vx, fnot, fconst, fand2; cbv -[not_step2 and_step2 interp2 tt ff]; ev2.
Qed.

Local Transparent interp2.
Theorem interp2_V : forall s, formula s -> interp2 @ s ==> V s.
Proof.
  intros s H; unfold interp2; apply Z_unfold.
  eapply eval_appl; [exact interp2_b_Qv|exact (Qv_app s H)].
Qed.
Local Opaque interp2.

(** ** The step programs, applied *)

Definition BB : Combination := ff '* tt.

Local Transparent not_step2 and_step2.
Lemma not_step2_app : forall r e v, r @ e ==> v -> not_step2 @ r @r e ==> 'S2[v, 'K1 BB].
Proof. intros r e v H; unfold not_step2, BB; ev2. Qed.

(** The value of [and_step2 @ r @ e1], once [r @ e1 ==> v1]. *)
Definition A2 (r v1 : Combination) : Combination :=
  'S2['K1 ('S1 v1),
      'S2['S2['K1 Lf, 'S2['K1 Lf, 'S2['K1 ('S1 ('K1 Lf)), 'S2['K1 ('S1 ('K1 Lf)),
            'S2['K1 ('S1 ('K1 ('S1 'I))), 'S2['K1 ('S1 ('K1 'K)), r]]]]]],
          'K1 ('K1 ('K1 ff))]].

(** The value of [and_step2 @ r @ e1 @ e2], once [r @ e1 ==> v1] and [r @ e2 ==> v2]. *)
Definition Rt (v2 : Combination) : Combination :=
  'S2['S2['K1 Lf, 'S2['K1 Lf, 'S2['K1 ('S1 'I), 'S2['K1 'K, v2]]]], 'K1 ('K1 ff)].
Definition Tand (v1 v2 : Combination) : Combination := 'S2[v1, Rt v2].

Lemma and_step2_app1 : forall r e1 v1, r @ e1 ==> v1 -> and_step2 @ r @r e1 ==> A2 r v1.
Proof. intros r e1 v1 H; unfold and_step2, A2; ev2. Qed.

Lemma A2_app : forall r e2 v1 v2, r @ e2 ==> v2 -> A2 r v1 @ e2 ==> Tand v1 v2.
Proof. intros r e2 v1 v2 H; unfold A2, Tand, Rt; ev2. Qed.
Local Opaque not_step2 and_step2.

(** The closed partial applications to the interpreter. *)
Definition NC1 : Combination := Eval vm_compute in program_of (not_step2 @ interp2).
Definition AC1 : Combination := Eval vm_compute in program_of (and_step2 @ interp2).
Lemma ns_NC1 : not_step2 @ interp2 ==> NC1. Proof. Local Transparent not_step2 and_step2 interp2. by_run3. Qed.
Lemma as_AC1 : and_step2 @ interp2 ==> AC1. Proof. by_run3. Qed.
Local Opaque not_step2 and_step2 interp2.

Lemma NC1_app : forall e v, interp2 @ e ==> v -> NC1 @ e ==> 'S2[v, 'K1 BB].
Proof.
  intros e v H; pose proof (not_step2_app _ _ _ H) as H2.
  destruct (appl_inv _ _ _ _ H2) as [w [Hw Hw2]].
  pose proof (eval_deterministic _ _ Hw _ ns_NC1) as ->; exact Hw2.
Qed.

Lemma AC1_app : forall e1 v1, interp2 @ e1 ==> v1 -> AC1 @ e1 ==> A2 interp2 v1.
Proof.
  intros e1 v1 H; pose proof (and_step2_app1 _ _ _ H) as H2.
  destruct (appl_inv _ _ _ _ H2) as [w [Hw Hw2]].
  pose proof (eval_deterministic _ _ Hw _ as_AC1) as ->; exact Hw2.
Qed.
