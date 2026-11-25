(** * Futamura probe 5, part C: power, curried power, and mix2.

    Numerals are positive and unary: [unum 1 = Lf], [unum (k+1) = Sm (unum k)]
    ([unum 0] is junk, also [Lf]).  Addition and multiplication are
    fixpoints:

      uadd 1 y = y+1        uadd (m+1) y = (uadd m y)+1
      mult 1 y = y         mult (m+1) y = uadd y (mult m y)

    [power] is uncurried on Church pairs:

      power p = p (\n.\x. case n of 1 -> x | m+1 -> mult (power (pair m x)) x)

    so [power @ (n '* x)] is [x] to the [n].  [cpower = curry @ power]
    (fut5_curry.v).  [cpower @ 3] is a value that still holds the
    application [cpower @ 2] in the form [S2[K1 (S2[I,K1 cpower]), pairv 2]];
    [mix] cannot touch it, but [mix2]'s pair rule can, and [mix2] turns
    [cpower @ 3] into the compiled [\x. mult (mult x x) x]. *)

From Stdlib Require Import String List NArith.
From BigStep Require Import tree typing functions fut_mix fut_count.
From BigStep Require Import fut5_mix fut5_curry.
Open Scope string_scope.
Set Default Proof Using "Type".

Ltac by_runX := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** ** Numerals and arithmetic *)

Fixpoint unum (k : nat) : Combination := match k with 0 => Lf | 1 => Lf | S k' => Sm (unum k') end.

Definition uadd_b : Combination := Eval cbv in to_tree (star "r" (star "n" (star "y"
  (''triage[Val Lf, star "m" (star "z" (Val Lf @@ (Ref "r" @@ Ref "m" @@ Ref "z"))), Val Lf]
     @@ Ref "n" @@ Ref "y")))).
Definition uadd : Combination := Z uadd_b.

Definition mult_b : Combination := Eval cbn -[uadd] in to_tree (star "r" (star "n" (star "y"
  (''triage[Val 'I, star "m" (star "z" (Val uadd @@ Ref "z" @@ (Ref "r" @@ Ref "m" @@ Ref "z"))), Val Lf]
     @@ Ref "n" @@ Ref "y")))).
Definition mult : Combination := Z mult_b.

Example uadd_3_2 : uadd @ unum 3 @r unum 2 ==> unum 5. Proof. by_runX. Qed.
Example mult_3_2 : mult @ unum 3 @r unum 2 ==> unum 6. Proof. by_runX. Qed.

(** ** Power, uncurried on Church pairs *)

Definition pch_b : Combination := Eval cbn -[mult pair_comb] in to_tree (star "r" (star "p"
  (Ref "p" @@ star "n" (star "x"
     (''triage[star "y" (Ref "y"),
               star "m" (star "y" (Val mult @@ (Ref "r" @@ (Val 'pair @@ Ref "m" @@ Ref "y")) @@ Ref "y")),
               Val Lf] @@ Ref "n" @@ Ref "x"))))).
Definition power : Combination := Z pch_b.

Theorem power_3_2 : power @ (unum 3 '* unum 2) ==> unum 8. Proof. by_runX. Qed.

(** ** The curried power *)

Definition cpower : Combination := Z (cbody pch_b).

Theorem curry_power : curry @ power ==> cpower. Proof. apply curry_Z. Qed.

Theorem cpower_3_2 : cpower @ unum 3 @r unum 2 ==> unum 8. Proof. by_runX. Qed.

(** [cpower @ 3] holds the application [cpower @ 2] as
    [S2[K1 (S2[I,K1 cpower]), pairv 2]]. *)
Definition cp3 : Combination := 'S2['S2['K1 mult, 'S2['K1 ('S2['I,'K1 cpower]), pairv (unum 2)]], 'I].

Theorem cpower_3 : cpower @ unum 3 ==> cp3. Proof. by_runX. Qed.

(** ** Blocked: the uncurried power at a static first component *)

Definition blocked : Combination := 'S2['K1 power, pairv (unum 3)].

Lemma blocked_apply : forall d v, power @ (unum 3 '* d) ==> v -> blocked @ d ==> v.
Proof.
  intros d v H; apply eval_s; eapply eval_appl; [apply eval_k|].
  eapply eval_appr; [apply pairv_apply|exact H].
Qed.

Theorem mix_blocked : mix @ blocked ==> blocked. Proof. by_runX. Qed.
Theorem mix2_blocked : mix2 @ blocked ==> blocked. Proof. by_runX. Qed.

(** The same, from the specification: [power] is a fixpoint, not an
    uncurry form [S2[I,K1 c]], so the pair rule does not apply. *)
Lemma MIX2_blocked : MIX2 blocked blocked.
Proof.
  unfold blocked, pairv. eapply M2_S; [apply M2_k1| |].
  - eapply M2_S; [apply M2_k1|apply M2_stem|]. apply S2_other; [reflexivity|discriminate|].
    intros c s E; discriminate E.
  - apply S2_other; [reflexivity|discriminate|]. intros c s E; discriminate E.
Qed.

(** ** mix2 compiles the curried power at 3 *)

Definition residual : Combination := Eval cbn -[mult] in
  to_tree (star "x" (Val mult @@ (Val mult @@ Ref "x" @@ Ref "x") @@ Ref "x")).

Lemma residual_shape : residual = 'S2['S2['K1 mult, 'S2[mult, 'I]], 'I].
Proof. reflexivity. Qed.

Theorem mix2_cp3 : mix2 @ cp3 ==> residual. Proof. by_runX. Qed.

(** The same through the specification, which also gives [same_apps]:
    the pair rule fires twice (at [cpower @ 2] and [cpower @ 1]) and the
    eta rule once (on [S2[K1 mult, I]]). *)
Definition cp2 : Combination := 'S2['S2['K1 mult, 'S2['K1 ('S2['I,'K1 cpower]), pairv (unum 1)]], 'I].
Lemma cpower_2 : cpower @ unum 2 ==> cp2. Proof. by_runX. Qed.
Lemma cpower_1 : cpower @ unum 1 ==> 'I. Proof. by_runX. Qed.

Lemma MIX2_I : MIX2 'I 'I.
Proof. eapply M2_S; [apply M2_stem|apply M2_stem|apply S2_no; reflexivity]. Qed.

Lemma MIX2_mult : MIX2 mult mult.
Proof.
  unfold mult, Z. eapply M2_S; [eapply M2_S; [apply M2_k1|apply M2_k1|apply S2_fix]|apply MIX2_I|].
  apply S2_no; reflexivity.
Qed.

Lemma MIX2_pairv : forall s, MIX2 (pairv s) (pairv s).
Proof.
  intros s; unfold pairv; eapply M2_S; [apply M2_k1|apply M2_stem|].
  apply S2_other; [reflexivity|discriminate|intros c s' E; discriminate E].
Qed.

Lemma MIX2_cp2 : MIX2 cp2 ('S2[mult, 'I]).
Proof.
  unfold cp2; eapply M2_S; [|apply MIX2_I|apply S2_no; reflexivity].
  eapply M2_S; [apply M2_k1| |apply S2_eta, MIX2_mult].
  eapply M2_S; [apply M2_k1|apply MIX2_pairv|].
  eapply S2_pair; [apply cpower_1|apply MIX2_I].
Qed.

Lemma MIX2_cp3 : MIX2 cp3 residual.
Proof.
  rewrite residual_shape; unfold cp3; eapply M2_S; [|apply MIX2_I|apply S2_no; reflexivity].
  eapply M2_S; [apply M2_k1| |].
  - eapply M2_S; [apply M2_k1|apply MIX2_pairv|].
    eapply S2_pair; [apply cpower_2|apply MIX2_cp2].
  - apply S2_other; [reflexivity|cbv [mult Z]; discriminate|].
    intros c s E; cbv [mult Z] in E; discriminate E.
Qed.

Theorem mix2_cpower_3 : cpower @ unum 3 ==> cp3 /\ mix2 @ cp3 ==> residual /\ same_apps cp3 residual.
Proof. split; [apply cpower_3|apply mix2_correct, MIX2_cp3]. Qed.

Theorem mix_cp3 : mix @ cp3 ==> cp3. Proof. by_runX. Qed.

Theorem residual_2 : residual @ unum 2 ==> unum 8. Proof. by_runX. Qed.
