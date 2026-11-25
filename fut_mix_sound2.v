(** * Futamura probe 1, part B: inverting mix, part 2 (the simplification step).

    The partial applications of [k1case] are identified by determinism with
    the forward lemmas of fut_mix.v, so that only small trees are inverted. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates fut_mix fut_mix_sound.
Set Default Proof Using "Type".

Local Opaque equal get_k1 mix k1case.

Ltac splitev H := repeat match goal with H : eval (Fk (Fk ?a ?b) (Sm ?c)) ?v |- _ =>
  let w := fresh "w" in let H1 := fresh "Hs" in let H2 := fresh "Hs" in
  destruct (appl_inv _ _ _ _ H) as [w [H1 H2]]; clear H end.

Ltac other_case := right; right; right; eexists; split; [reflexivity|split; [reflexivity|split; [assumption|reflexivity]]].

Lemma simp_inv : forall k q1 q2 g f w ja jb jc, evaln ja (simp @ mix) q1 -> evaln jb (q1 @ g) q2 -> evaln jc (q2 @ f) w ->
  ja < k -> jb < k -> jc < k ->
  (k1_of g = Lf /\ w = 'S2[g,f]) \/
  (exists a b c, g = 'K1 a /\ f = 'K1 b /\ a <> self_apply /\ a @ b ==> c /\ w = 'K1 c) \/
  (exists b, g = 'K1 self_apply /\ f = 'K1 b /\ w = 'S2['K1 self_apply, 'K1 b]) \/
  (exists a j, g = 'K1 a /\ f = 'I /\ evaln j (mix @ a) w /\ j < k) \/
  (exists a, g = 'K1 a /\ k1_of f = Lf /\ f <> 'I /\ w = 'S2['K1 a, f]).
Proof.
  intros k q1 q2 g f w ja jb jc H1 H2 H3 Hk1 Hk2 Hk3; unfold simp in H1.
  pose proof (get_k1_spec g) as Hg.
  destruct (k1case_partial mix) as [p0 Hp0].
  destruct g as [|u|[|a|x1 x2] y]; cbn [k1_of] in Hg.
  1,2,4,5: left; split; [reflexivity|]; crunchm; reflexivity.
  right.
  destruct (combination_eq_dec f 'I) as [->|EI].
  - pose proof (k1case_val_other mix y 'I _ eq_refl (idcase_val_I mix y)) as HK. splitev HK.
    crunchm. unfold recapp in *. crunchm.
    right; right; left; do 2 eexists; split; [reflexivity|split; [reflexivity|split; [eassumption|lia]]].
  - destruct (k1_of f) eqn:Ef.
    + pose proof (k1case_val_other mix y f _ Ef (idcase_val_other mix y f EI)) as HK. splitev HK.
      crunchm. other_case.
    + destruct f as [|fu|[|x|x1 x2] b]; cbn in Ef; try discriminate. injection Ef as <-.
      destruct (combination_eq_dec y self_apply) as [->|E].
      * pose proof (k1case_val_k1 mix self_apply b _ (rule1_val_fix b ('K1 b))) as HK. splitev HK.
        crunchm. right; left; eexists; split; [reflexivity|split; reflexivity].
      * pose proof (k1case_val_k1 mix y b _ (rule1_val_redex y b ('K1 b) E)) as HK. splitev HK.
        crunchm. unfold k1app in *. crunchm.
        left; do 3 eexists; split; [reflexivity|split; [reflexivity|split; [exact E|split; [eassumption|reflexivity]]]].
    + destruct f as [|fu|[|x|x1 x2] b]; cbn in Ef; discriminate.
Qed.
