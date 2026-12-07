(** * Futamura probe 17: partial evaluation with the light bwalk.

    Barry (2026-11-24): "do the light-bwalk version in 6.4".
    [pe_walk R = \p.\s. walk R (S2[K1 p, pair s])], as fut14_pe.v with the
    light bwalk of probe 16, which holds no ontology. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness functions fut_mix fut5_mix fut6_pe fut7_opt fut9_typed.
From BigStep Require Import fut11_walk fut16_lwalk fut16_hsound2.
Open Scope string_scope.
Set Default Proof Using "Type".

Definition pe_opt_statrec (R : rules) : Combination := Eval cbn -[opt_statrec pair_comb] in to_tree
  (star "p" (star "s" (Val (opt_statrec R) @@ ''S2[''K1 (Ref "p"), op pair_comb @@ Ref "s"]))).

Theorem pe_opt_statrec_concrete : forall R, concreteb (pe_opt_statrec R) = true.
Proof. intros [[|] [|] [|] [|]]; vm_compute; reflexivity. Qed.

Theorem pe_opt_statrec_self_typed : forall O R, infer O @ pe_opt_statrec R ==> Sm (pe_opt_statrec R).
Proof. intros O R; apply concrete_is_self_typed, pe_opt_statrec_concrete. Qed.

Local Opaque opt_statrec pair_comb.

Lemma pe_opt_statrec_iff : forall R p s q, pe_opt_statrec R @ p @r s ==> q <-> opt_statrec R @ 'S2['K1 p, pairv s] ==> q.
Proof.
  intros R p s q; pose proof (pair_eval s) as Hp; split; intros H.
  - unfold pe_opt_statrec in H. crunch.
  - unfold pe_opt_statrec. ev2.
Qed.

Theorem pe_opt_statrec_correct : forall R p s q d v, pe_opt_statrec R @ p @r s ==> q ->
  (q @ d ==> v <-> p @ (s '* d) ==> v).
Proof.
  intros R p s q d v Hq. apply pe_opt_statrec_iff in Hq.
  rewrite <- staged_iff. split; intro H; apply (opt_statrec_optimiser R _ _ d v Hq); exact H.
Qed.

Theorem pe_opt_statrec_sound : forall O R p s q T U V, ontology_sound O -> pe_opt_statrec R @ p @r s ==> q ->
  infer O @ 'S2['K1 p, pairv s] ==> Sm T -> tp O @ T @r U ==> Sm V ->
  exists T', infer O @ q ==> Sm T' /\ tp O @ T' @r U ==> Sm V.
Proof.
  intros O R p s q T U V HO Hq HT HV. apply pe_opt_statrec_iff in Hq.
  exact (proj2 (opt_statrec_sound_optimiser O R HO) _ _ Hq T U V HT HV).
Qed.
