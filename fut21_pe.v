(** * Futamura probe 21, part B: partial evaluation over any optimiser o.
    [pe o  = \p.\s. o (S2[K1 p, pair s])]   (uncurried)
    [cpe o = \p.\s. o (p s)]                 (curried)
    Correct for any optimiser; keeps types for any typed optimiser;
    concrete when o is.  The light-bwalk version is the instance o = walk R. *)
From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness functions fut_mix fut5_mix fut6_pe fut7_opt fut9_typed.
From BigStep Require Import fut5_power fut11_walk fut12_power fut16_lwalk fut16_hsound2 fut17_pe fut16_power.
From BigStep Require Import fut21_residual.
Open Scope string_scope.
Set Default Proof Using "Type".

Definition pe (o : Combination) : Combination := Eval cbn -[pair_comb] in to_tree
  (star "p" (star "s" (Val o @@ ''S2[''K1 (Ref "p"), op pair_comb @@ Ref "s"]))).

Definition cpe (o : Combination) : Combination := Eval cbn in to_tree
  (star "p" (star "s" (Val o @@ (Ref "p" @@ Ref "s")))).

Theorem pe_opt_statrec_is_pe : forall R, pe_opt_statrec R = pe (opt_statrec R).
Proof. reflexivity. Qed.

Local Opaque pair_comb.

Theorem pe_concrete : forall o, concreteb o = true -> concreteb (pe o) = true.
Proof.
  intros o Ho. unfold pe. cbn [concreteb label_pair negb andb].
  rewrite ?Ho; vm_compute; reflexivity.
Qed.

Theorem cpe_concrete : forall o, concreteb o = true -> concreteb (cpe o) = true.
Proof.
  intros o Ho. unfold cpe. cbn [concreteb label_pair negb andb].
  rewrite ?Ho; reflexivity.
Qed.

Lemma pe_iff : forall o p s q, pe o @ p @r s ==> q <-> o @ 'S2['K1 p, pairv s] ==> q.
Proof.
  intros o p s q; pose proof (pair_eval s) as Hp; split; intros H.
  - unfold pe in H. crunch.
  - unfold pe. ev2.
Qed.

Lemma cpe_iff : forall o p s q, cpe o @ p @r s ==> q <-> exists u, p @ s ==> u /\ o @ u ==> q.
Proof.
  intros o p s q; split; intros H.
  - unfold cpe in H. crunch; eauto.
  - destruct H as [u [Hu Hq]]. unfold cpe. ev2.
Qed.

Theorem pe_correct : forall o p s q d v, optimiser o -> pe o @ p @r s ==> q ->
  (q @ d ==> v <-> p @ (s '* d) ==> v).
Proof.
  intros o p s q d v Ho Hq. apply pe_iff in Hq.
  rewrite <- staged_iff. split; intro H; apply (Ho _ _ d v Hq); exact H.
Qed.

Theorem cpe_correct : forall o p s u q, optimiser o -> p @ s ==> u -> cpe o @ p @r s ==> q ->
  same_apps u q.
Proof.
  intros o p s u q Ho Hu Hq d v. apply cpe_iff in Hq as [u' [Hu' Hq]].
  pose proof (eval_deterministic _ _ Hu _ Hu') as <-. exact (Ho _ _ d v Hq).
Qed.

Theorem pe_typed : forall O o p s q T U V, typed_optimiser O o -> pe o @ p @r s ==> q ->
  infer O @ 'S2['K1 p, pairv s] ==> Sm T -> tp O @ T @r U ==> Sm V ->
  exists T', infer O @ q ==> Sm T' /\ tp O @ T' @r U ==> Sm V.
Proof.
  intros O o p s q T U V [_ Ho] Hq HT HV. apply pe_iff in Hq. exact (Ho _ _ Hq T U V HT HV).
Qed.

Theorem cpe_typed : forall O o p s u q T U V, typed_optimiser O o -> p @ s ==> u -> cpe o @ p @r s ==> q ->
  infer O @ u ==> Sm T -> tp O @ T @r U ==> Sm V ->
  exists T', infer O @ q ==> Sm T' /\ tp O @ T' @r U ==> Sm V.
Proof.
  intros O o p s u q T U V [_ Ho] Hu Hq HT HV. apply cpe_iff in Hq as [u' [Hu' Hq]].
  pose proof (eval_deterministic _ _ Hu _ Hu') as <-. exact (Ho _ _ Hq T U V HT HV).
Qed.

(** The examples, with the one simplifier simp_all (R_mix3). *)
Theorem cpe_power : cpe (opt_statrec R_mix3) @ spower @r unum 3 ==> residual.
Proof. apply cpe_iff. exists sp3. split; [apply spower_3|apply fut21_residual.opt_statrec_all_sp3]. Qed.

Theorem pe_power : pe (opt_statrec R_mix3) @ power @r unum 3 ==> residual.
Proof. apply pe_iff. apply fut16_power.opt_statrec_blocked. Qed.

(** Specialisers (Barry 2026-11-25: "If opt is an optimiser then cpe[opt] is a specialiser."). *)
Definition specialiser (sp : Combination) : Prop :=
  forall p s q u, sp @ p @r s ==> q -> p @ s ==> u -> same_apps q u.

Definition uncurried_specialiser (sp : Combination) : Prop :=
  forall p s q d v, sp @ p @r s ==> q -> (q @ d ==> v <-> p @ (s '* d) ==> v).

Theorem cpe_specialiser : forall opt, optimiser opt -> specialiser (cpe opt).
Proof.
  intros opt Ho p s q u Hq Hu d v. symmetry. exact (cpe_correct opt p s u q Ho Hu Hq d v).
Qed.

Theorem pe_specialiser : forall opt, optimiser opt -> uncurried_specialiser (pe opt).
Proof. intros opt Ho p s q d v Hq. exact (pe_correct opt p s q d v Ho Hq). Qed.

(** Barry (2026-11-25): Fig 27 line [cpe[branch_statrec] @ spower @ 3 ==> residual]. *)
Corollary cpe_branch_statrec_power : cpe (branch_statrec R_mix3) @ spower @r unum 3 ==> residual.
Proof. apply cpe_iff. exists sp3. split; [apply spower_3|apply branch_statrec_all_sp3]. Qed.
