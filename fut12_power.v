(** * Futamura probe 12: power through the bwalk, as numbered theorems.

    Barry (2026-11-24): "use the one without pairs" (the staged curried
    power of paper_fut2 Section 4, until now only in a scratch file), and
    add bwalk theorems for power.

    [spower] is the staged power: the case on [n] comes before [\x], and
    bracket abstraction lifts the recursive call [r m] out of [\x].
    [spower @ 3] evaluates the recursion and gives [sp3]; the bwalk over
    static and eta then removes the one eta redex and gives [residual]. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing functions fut_mix fut_mix_sound3 fut5_mix fut5_curry fut5_power
  fut6_mix fut6_sound2 fut6_pe fut6_power.
From BigStep Require Import fut11_walk fut11_sound3 fut11_rules fut11_carrier fut11_ontology fut11_opt
  fut11_power fut11_cwalk fut11_csound2 fut11_copt.
Open Scope string_scope.
Set Default Proof Using "Type".

Ltac by_run12 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** ** The staged power *)

(** [spower = fix \r.\n. case n of 1 => \x.x | m+1 => \x. mult (r m x) x],
    on the unary numerals of fut5_power.v ([unum 1 = Lf]). *)
Definition spower_b : Combination := Eval cbn -[mult] in to_tree
  (star "r" (star "n"
    (''triage[Val 'I,
              star "m" (star "x" (Val mult @@ (Ref "r" @@ Ref "m" @@ Ref "x") @@ Ref "x")),
              Val Lf] @@ Ref "n"))).

Definition spower : Combination := Z spower_b.

Definition sp3 : Combination := 'S2['S2['K1 mult, 'S2['S2['K1 mult, 'I], 'I]], 'I].

Theorem spower_3 : spower @ unum 3 ==> sp3.
Proof. by_run12. Qed.

Theorem spower_3_2 : spower @ unum 3 @r unum 2 ==> unum 8.
Proof. by_run12. Qed.

(** ** The walks on power *)

Lemma mix_sp3 : mix @ sp3 ==> residual. Proof. by_run12. Qed.

(** Curried (staged): static and eta suffice. *)
Theorem branch_statrec_sp3 : branch_statrec R_mix @ sp3 ==> residual.
Proof. apply branch_statrec_mix, mix_sp3. Qed.

(** Curried through [curry]: the pair rule is needed. *)
Theorem branch_statrec_cp3 : branch_statrec R_mix2 @ cp3 ==> residual.
Proof. apply branch_statrec_complete, MIX2_WALK, MIX2_cp3. Qed.

(** Uncurried: the naive tree needs the pair and unfold rules. *)
Theorem branch_statrec_blocked : branch_statrec R_mix3 @ blocked ==> residual.
Proof. apply branch_statrec_mix3, (proj1 (partial_eval_iff power (unum 3) residual)), partial_eval_power_3. Qed.

(** ** Through Optimise *)

Theorem opt_branch_statrec_sp3 : opt_branch_statrec R_mix @ sp3 ==> residual.
Proof. apply opt_by_untagged; [reflexivity|apply branch_statrec_sp3]. Qed.

Theorem cwalk_sp3 : cwalk optimise_ontology R_mix @ sp3 ==> residual.
Proof. by_run12. Qed.

Theorem opt_cwalk_sp3 : opt_cwalk R_mix @ sp3 ==> residual.
Proof. apply opt_by_untagged; [reflexivity|apply cwalk_sp3]. Qed.
