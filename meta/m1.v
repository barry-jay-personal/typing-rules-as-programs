(** * Meta-theory of dependently typed tree calculus, part 1 (2026-12-01).
    Types are a Rocq datatype; a dependent function type takes a Rocq
    function as its family, so no term variables occur in trees or types.
    The meaning of v : T, for a value v, is defined by recursion on T. *)
From Stdlib Require Import String List.
From BigStep Require Import tree typing paper_ontology booleans functions.
Local Notation PO := paper_ontology.

Inductive Ty : Type :=
| TBase (B : Combination)                   (* a type of the companion *)
| TPi (A : Ty) (F : Combination -> Ty)      (* dependent functions *)
| TStar                                     (* the types, as trees *)
| TEval (e : Combination).                  (* the type that e evaluates to *)

Fixpoint has (v : Combination) (T : Ty) : Prop :=
  match T with
  | TBase B => infer PO @ v ==> Sm B
  | TPi A F => forall a, has a A -> exists w, v @ a ==> w /\ has w (F a)
  | TStar => True
  | TEval e => exists t, e ==> t /\ infer PO @ v ==> Sm t
  end.

(** An expression has type T when it evaluates to a value of type T. *)
Definition hasE (e : Combination) (T : Ty) : Prop := exists v, e ==> v /\ has v T.

(** Application: a function of type Pi A F, applied to a value of type A. *)
Lemma app_sound : forall f a A F, has f (TPi A F) -> has a A -> exists w, f @ a ==> w /\ has w (F a).
Proof. intros f a A F Hf Ha; exact (Hf a Ha). Qed.

(** ** Examples *)

(** The polymorphic identity, Pi X:*. X -> X, is K1 I. *)
Definition Arrow (A B : Ty) : Ty := TPi A (fun _ => B).
Definition IdTy : Ty := TPi TStar (fun X => Arrow (TBase X) (TBase X)).
Theorem id_typed : has ('K1 'I) IdTy.
Proof.
  intros X _. exists 'I. split; [apply eval_k|].
  intros b Hb. exists b. split; [apply I_eval|exact Hb].
Qed.

(** Leibniz equality: Eq A x y = Pi P:A -> *. P x -> P y. *)
Definition Eq (A : Ty) (x y : Combination) : Ty :=
  TPi (Arrow A TStar) (fun P => Arrow (TEval (P @ x)) (TEval (P @ y))).
(** refl = \P. \p. p, which is K1 I again. *)
Theorem refl_typed : forall A x, has ('K1 'I) (Eq A x x).
Proof.
  intros A x P _. exists 'I. split; [apply eval_k|].
  intros p Hp. exists p. split; [apply I_eval|exact Hp].
Qed.

(** ** Consistency: no value proves tt = ff. *)
Lemma bool_values : forall a, infer PO @ a ==> Sm Bool -> a = tt \/ a = ff.
Proof.
  intros a H. destruct (no_junk PO _ _ H) as [c [C [D [-> [Hc [HD HG]]]]]].
  pose proof (eval_deterministic _ _ HD _ (PO_static bool_nm D_bool ltac:(vm_compute; reflexivity))) as E; inversion E; subst.
  destruct (guard_of_bool _ HG) as [->| ->];
    (apply (concrete_type_forces PO) in Hc; [subst c|reflexivity]); [left|right]; reflexivity.
Qed.

(** P b = b (Bool * Empty): Bool at tt, Empty at ff. *)
Definition P_ttff : Combination := 'S2['I, 'K1 (Bool '* Empty)].
Lemma P_tt : P_ttff @ tt ==> Bool. Proof. apply (runp_sound 100); vm_compute; reflexivity. Qed.
Lemma P_ff : P_ttff @ ff ==> Empty. Proof. apply (runp_sound 100); vm_compute; reflexivity. Qed.
Lemma tt_Bool : infer PO @ tt ==> Sm Bool. Proof. apply (runp_sound 400); vm_compute; reflexivity. Qed.

Theorem no_proof_tt_ff : forall r, ~ has r (Eq (TBase Bool) tt ff).
Proof.
  intros r H.
  assert (HP : has P_ttff (Arrow (TBase Bool) TStar)).
  { intros a Ha. cbn in Ha. destruct (bool_values _ Ha) as [-> | ->]; [exists Bool; split; [exact P_tt|exact I]|exists Empty; split; [exact P_ff|exact I]]. }
  destruct (H _ HP) as [w [_ Hw]].
  destruct (Hw tt (ex_intro _ Bool (conj P_tt tt_Bool))) as [w' [_ [t [Ht Hw']]]].
  pose proof (eval_deterministic _ _ Ht _ P_ff) as ->.
  exact (no_value_Empty _ Hw').
Qed.
Print Assumptions no_proof_tt_ff.
