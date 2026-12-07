(** * Meta-theory, sixth version (2026-12-01): the value rule for frozen
    types is Lock; the semantic rule Conv is replaced by Lock and Unlock for
    expressions, whose side conditions are evaluations (Barry).  Fifth version:
    * is replaced by forall F,
    quantifying over all values (Barry).  Otherwise the fourth version: as the third, but function
    types are read by partial correctness: if v a evaluates, its value has
    the type (totality postponed, Barry).  Formerly:  Types may contain frozen
    expressions |e|, kept as data; families of dependent function types take
    frozen expressions; application is typed without evaluating the
    argument: e1 e2 : F |e2|, provided F respects evaluation. *)
From Stdlib Require Import String List Bool Arith Lia.
From BigStep Require Import tree typing soundness paper_ontology booleans functions identifiers.
Local Notation PO := paper_ontology.

Inductive Ty : Type :=
| TPi (A : Ty) (F : Combination -> Ty)      (* F takes a frozen expression *)
| TAll (F : Combination -> Ty)              (* over all values *)
| TFrz (e : Combination).                   (* |e| *)

Fixpoint has (v : Combination) (T : Ty) : Prop :=
  match T with
  | TPi A F => forall a, has a A -> forall w, v @ a ==> w -> has w (F (Sm a))
  | TAll F => forall a w, v @ a ==> w -> has w (F (Sm a))
  | TFrz e => exists t, e ==> t /\ infer PO @ v ==> Sm t
  end.
Definition hasP (e : Combination) (T : Ty) : Prop := forall v, e ==> v -> has v T.

(** The companion's type v is the frozen value |v|. *)
Definition base (B : Combination) : Ty := TFrz (Sm B).
Lemma has_base : forall v B, has v (base B) <-> infer PO @ v ==> Sm B.
Proof.
  intros v B; split; [intros [t [Ht H]]; inversion Ht; subst; exact H|intros H; exists B; split; [apply eval_val|exact H]].
Qed.

(** A family respects evaluation: an expression and its value give types
    with the same values. *)
Definition respects (F : Combination -> Ty) : Prop :=
  forall e v, e ==> v -> forall w, has w (F e) <-> has w (F (Sm v)).

Inductive V : Combination -> Ty -> Prop :=
| V_leaf : V Lf (base Lf)
| V_stem : forall u U, V u (base U) -> V (Sm u) (base (Sm U))
| V_fork : forall u1 u2 U1 U2, tag_of (Fk u1 u2) = None -> V u1 (base U1) -> V u2 (base U2) ->
    label_pair U1 U2 = false -> V (Fk u1 u2) (base (Fk U1 U2))
| V_tag : forall f n F D, V f (base F) -> PO @ n @r tp PO ==> Sm D ->
    guard_of @ D @r F ==> 'K -> V ('tagged[f,n]) (base ('label[n]))
| V_pi : forall v A F, (forall a, has a A -> forall w, v @ a ==> w -> V w (F (Sm a))) -> V v (TPi A F)
| V_all : forall v F, (forall a w, v @ a ==> w -> V w (F (Sm a))) -> V v (TAll F)
| V_lock : forall v e t, e ==> t -> V v (base t) -> V v (TFrz e).

Inductive E : Combination -> Ty -> Prop :=
| E_val : forall v T, V v T -> E (Sm v) T
| E_app : forall e1 e2 A F, E e1 (TPi A F) -> E e2 A -> respects F -> E (Fk e1 e2) (F e2)
| E_app_all : forall e1 e2 F, E e1 (TAll F) -> respects F -> E (Fk e1 e2) (F e2)
| E_app_base : forall e1 e2 F U R, E e1 (base F) -> E e2 (base U) -> tp PO @ F @r U ==> Sm R ->
    E (Fk e1 e2) (base R)
| E_lock : forall e e' t, E e (base t) -> e' ==> t -> E e (TFrz e')
| E_unlock : forall e e' t, E e (TFrz e') -> e' ==> t -> E e (base t).

Fixpoint V_sound (v : Combination) (T : Ty) (H : V v T) {struct H} : has v T :=
  match H in V v T return has v T with
  | V_leaf => proj2 (has_base _ _) (infer_leaf PO)
  | V_stem u U H1 => proj2 (has_base _ _) (infer_stem PO u U (proj1 (has_base _ _) (V_sound _ _ H1)))
  | V_fork u1 u2 U1 U2 Ht H1 H2 HL => proj2 (has_base _ _)
      (infer_fork PO u1 u2 U1 U2 Ht (proj1 (has_base _ _) (V_sound _ _ H1)) (proj1 (has_base _ _) (V_sound _ _ H2)) HL)
  | V_tag f n F D H1 HD HG => proj2 (has_base _ _) (infer_tag PO f n F D (proj1 (has_base _ _) (V_sound _ _ H1)) HD HG)
  | V_pi v A F Hall => fun a Ha w Hw => V_sound _ _ (Hall a Ha w Hw)
  | V_all v F Hall => fun a w Hw => V_sound _ _ (Hall a w Hw)
  | V_lock v e t He H1 => ex_intro _ t (conj He (proj1 (has_base _ _) (V_sound _ _ H1)))
  end.

Theorem E_sound : forall e T, E e T -> hasP e T.
Proof.
  intros e T H; induction H as [v T H|e1 e2 A F H1 IH1 H2 IH2 HF|e1 e2 F H1 IH1 HF|e1 e2 F U R H1 IH1 H2 IH2 HR|e e' t H IH Ht|e e' t H IH Ht];
    intros w Hw.
  - inversion Hw; subst. exact (V_sound _ _ H).
  - destruct (eval_pair_inv _ _ _ Hw) as [f [a [Hf [Ha Happ]]]].
    apply (HF e2 a Ha). exact (IH1 f Hf a (IH2 a Ha) w Happ).
  - destruct (eval_pair_inv _ _ _ Hw) as [f [a [Hf [Ha Happ]]]].
    apply (HF e2 a Ha). exact (IH1 f Hf a w Happ).
  - destruct (eval_pair_inv _ _ _ Hw) as [f [u [Hf [Hu Happ]]]].
    apply has_base. exact (tp_sound PO paper_ontology_sound f u w F U R
      (proj1 (has_base _ _) (IH1 f Hf)) (proj1 (has_base _ _) (IH2 u Hu)) HR Happ).
  - exists t; split; [exact Ht|]. apply (proj1 (has_base _ _)), IH, Hw.
  - destruct (IH w Hw) as [t' [Ht' Hv]]. pose proof (eval_deterministic _ _ Ht' _ Ht) as ->.
    apply has_base, Hv.
Qed.
Print Assumptions E_sound.

(** Families made from frozen applications respect evaluation. *)
Lemma frz_app_respects : forall g, respects (fun e => TFrz (Fk g e)).
Proof.
  intros g e v He w; cbn [has]; split; intros [t [Ht Hw]]; exists t; split; try exact Hw.
  - destruct (eval_pair_inv _ _ _ Ht) as [x [y [Hx [Hy Hxy]]]].
    pose proof (eval_deterministic _ _ Hy _ He) as ->. eapply eval_pair; [exact Hx|apply eval_val|exact Hxy].
  - destruct (eval_pair_inv _ _ _ Ht) as [x [y [Hx [Hy Hxy]]]]. inversion Hy; subst.
    eapply eval_pair; [exact Hx|exact He|exact Hxy].
Qed.
