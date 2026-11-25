(** * Futamura probe 19, part C6: typed power through the untagging walk.

    Both the naive tree of typed uncurried power at 3 and the staged typed
    power at 3 are compiled to the same residual

      tresidual = \x. mul (mul (mul (1 * x) * x) * x)

    in which the typed recursion, its update, its seed and every function
    tag are gone.  [mul] is the Scott multiplication on pairs (the carrier
    of [mulL]); [1 * x] is [pairv 1 @ x]. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness functions booleans department scott_arithmetic
  function_recursion_paper fut5_mix fut5_power fut12_power fut11_walk fut16_lwalk fut16_carrier fut16_ontology fut16_opt.
From BigStep Require Import fut19_tpower fut19_uwalk fut19_usound2 fut19_utypes fut19_member.
Set Default Proof Using "Type".
Local Notation OL := OLont.

Ltac by_runT := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Definition tresidual : Combination :=
  'S2['K1 mul, 'S2['S2['K1 'pair, 'S2['K1 mul, 'S2['S2['K1 'pair, 'S2['K1 mul, pairv (numeral 1)]], 'I]]], 'I]].

Theorem tresidual_2 : tresidual @ numeral 2 ==> numeral 8. Proof. by_runT. Qed.
Theorem tresidual_3 : tresidual @ numeral 3 ==> numeral 27. Proof. by_runT. Qed.

(** ** Uncurried: the partial evaluator at 3 *)

Theorem uwalk_naive3 : uwalk R_mix3 @ naive3 ==> tresidual. Proof. by_runT. Qed.
Theorem uwalk2_naive3 : uwalk R_mix2 @ naive3 ==> tresidual. Proof. by_runT. Qed.

Theorem pe_uwalk_tpow : pe_uwalk R_mix2 @ tpow @r numeral 3 ==> tresidual.
Proof. apply pe_uwalk_iff, uwalk2_naive3. Qed.

(** The residual computes [tpow] at [3 * d], for every [d]. *)
Corollary tresidual_correct : forall d v, tresidual @ d ==> v <-> tpow @ (numeral 3 '* d) ==> v.
Proof. intros d v; exact (pe_uwalk_correct R_mix2 tpow (numeral 3) tresidual d v pe_uwalk_tpow). Qed.

(** The residual is typed, at a type whose application to [Nat] is [Nat],
    by soundness of the walk alone. *)
Corollary tresidual_typed : exists T, infer OL @ tresidual ==> Sm T /\ tp OL @ T @r Nat ==> Sm Nat.
Proof.
  destruct infer_naive3 as [HT HV].
  exact (pe_uwalk_sound R_mix2 tpow (numeral 3) tresidual T_naive3 Nat Nat pe_uwalk_tpow HT HV).
Qed.

(** With static and eta alone the pair rule is missing: the uncurried
    body is unfolded once and stops. *)
Theorem uwalk_mix_naive3_stuck : exists v, uwalk R_mix @ naive3 ==> v /\ v <> tresidual.
Proof. eexists; split; [by_runT|vm_compute; discriminate]. Qed.

(** ** Staged: the carrier optimiser on [tspow @ 3] *)

Theorem ucarrier_stp3 : ucarrier R_mix @ stp3 ==> lam tresidual Nat Nat. Proof. by_runT. Qed.
Theorem ucarrier3_stp3 : ucarrier R_mix3 @ stp3 ==> lam tresidual Nat Nat. Proof. by_runT. Qed.

Lemma infer_stp3 : infer OL @ stp3 ==> Sm (Fun Nat Nat).
Proof.
  apply (tp_sound OL OLont_sound tspow (numeral 3) stp3 (Fun Nat (Fun Nat Nat)) Nat (Fun Nat Nat));
    [exact infer_tspow|by_runT|by_runT|exact tspow_3].
Qed.

(** The compiled function keeps the type [Nat -> Nat], by soundness. *)
Corollary lam_tresidual_typed : infer OL @ lam tresidual Nat Nat ==> Sm (Fun Nat Nat).
Proof. exact (ucarrier_keeps_fun R_mix stp3 _ Nat Nat infer_stp3 ucarrier_stp3). Qed.

Corollary lam_tresidual_2 : lam tresidual Nat Nat @ numeral 2 ==> numeral 8.
Proof. apply tagged_eval, tresidual_2. Qed.

(** ** Sizes (nodes) *)
Theorem uwalk_sizes : tree_size (uwalk R_mix) = 8176 /\ tree_size (uwalk R_mix2) = 9683 /\
  tree_size (uwalk R_mix3) = 13550.
Proof. split; [|split]; vm_compute; reflexivity. Qed.
Theorem ucarrier_sizes : tree_size (ucarrier R_mix) = 9244 /\ tree_size (ucarrier R_mix2) = 10751 /\
  tree_size (ucarrier R_mix3) = 14618.
Proof. split; [|split]; vm_compute; reflexivity. Qed.
Theorem opt_statrec_sizes : tree_size (opt_statrec R_mix) = 2726 /\ tree_size (opt_statrec R_mix3) = 8100.
Proof. split; vm_compute; reflexivity. Qed.
Theorem power_sizes : tree_size tpow = 8479 /\ tree_size tspow = 8424 /\ tree_size tresidual = 16127 /\
  tree_size mul = 5305 /\ tree_size residual = 428.
Proof. split; [|split; [|split; [|split]]]; vm_compute; reflexivity. Qed.
