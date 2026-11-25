(** * Futamura probe 19, part A: typed power, built as a typed recursive function. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates department
  scott_arithmetic function_recursion_paper cites_functions fut5_mix fut11_walk fut16_lwalk fut16_carrier fut16_ontology fut16_opt.
Open Scope string_scope.
Set Default Proof Using "Type".
Local Notation OL := OLont.

Ltac by_run19 := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

Definition NNt : Combination := Nat '* Nat.
Definition mulL : Combination := lam mul NNt Nat.
Definition baseL : Combination := lam ('K1 (numeral 1)) Nat Nat.

(** Uncurried: [upow r = mk_fun (\q. q (\n.\x. n (baseL * \m. mk_fun (\y. mulL (pair (r (pair m y)) y))) x))]. *)
Definition upow_body : Combination := Eval cbn -[mk_fun mulL baseL NNt] in to_tree
  (star "r" (op (mk_fun NNt Nat) @@ star "q" (Ref "q" @@ star "n" (star "x"
     ((Ref "n" @@ (Val baseL ''* star "m" (op (mk_fun Nat Nat) @@ star "y"
         (Val mulL @@ (Val 'pair @@ (Ref "r" @@ (Val 'pair @@ Ref "m" @@ Ref "y")) @@ Ref "y")))))
      @@ Ref "x"))))).
Definition upow_f : Combination := lam upow_body (Fun NNt Nat) (Fun NNt Nat).
Definition upow_seed : Combination := lam ('K1 zero) NNt Nat.
Definition tpow : Combination := fix_function_upd NNt Nat upow_f upow_seed.

(** Staged: [spow r = mk_fun (\n. n (baseL * \m. mk_fun (\y. mulL (pair (r m y) y))))]. *)
Definition spow_body : Combination := Eval cbn -[mk_fun mulL baseL Fun] in to_tree
  (star "r" (op (mk_fun Nat (Fun Nat Nat)) @@ star "n"
     (Ref "n" @@ (Val baseL ''* star "m" (op (mk_fun Nat Nat) @@ star "y"
         (Val mulL @@ (Val 'pair @@ (Ref "r" @@ Ref "m" @@ Ref "y") @@ Ref "y"))))))).
Definition spow_f : Combination := lam spow_body (Fun Nat (Fun Nat Nat)) (Fun Nat (Fun Nat Nat)).
Definition spow_seed : Combination := lam ('K1 baseL) Nat (Fun Nat Nat).
Definition tspow : Combination := fix_function_upd Nat (Fun Nat Nat) spow_f spow_seed.

(** ** Types, in the light ontology [OLont] *)

Theorem infer_mulL : infer OL @ mulL ==> Sm (Fun NNt Nat). Proof. by_run19. Qed.
Theorem infer_upow_f : infer OL @ upow_f ==> Sm (Fun (Fun NNt Nat) (Fun NNt Nat)). Proof. by_run19. Qed.
Theorem infer_upow_seed : infer OL @ upow_seed ==> Sm (Fun NNt Nat). Proof. by_run19. Qed.
Theorem infer_tpow : infer OL @ tpow ==> Sm (Fun NNt Nat). Proof. by_run19. Qed.
Theorem infer_spow_f : infer OL @ spow_f ==> Sm (Fun (Fun Nat (Fun Nat Nat)) (Fun Nat (Fun Nat Nat))). Proof. by_run19. Qed.
Theorem infer_spow_seed : infer OL @ spow_seed ==> Sm (Fun Nat (Fun Nat Nat)). Proof. by_run19. Qed.
Theorem infer_tspow : infer OL @ tspow ==> Sm (Fun Nat (Fun Nat Nat)). Proof. by_run19. Qed.

(** ** Values *)

Theorem tpow_3_2 : tpow @ (numeral 3 '* numeral 2) ==> numeral 8. Proof. by_run19. Qed.
Theorem tpow_0_2 : tpow @ (numeral 0 '* numeral 2) ==> numeral 1. Proof. by_run19. Qed.
Theorem tspow_3_2 : tspow @ numeral 3 @r numeral 2 ==> numeral 8. Proof. by_run19. Qed.
Theorem tspow_0_2 : tspow @ numeral 0 @r numeral 2 ==> numeral 1. Proof. by_run19. Qed.

(** One step of the recursion: [tpow @ x] is [upow_f @ tpow @ x]. *)
Corollary tpow_step : forall x v, upow_f @ tpow @r x ==> v -> tpow @ x ==> v.
Proof.
  intros x v H; unfold tpow; apply cites_functions.fix_function_upd_eval_step; [reflexivity|exact H].
Qed.

(** ** The naive tree of the partial evaluator at 3, and the staged power at 3 *)

Definition naive3 : Combination := 'S2['K1 tpow, pairv (numeral 3)].
Definition stp3 : Combination := Eval vm_compute in match runp 40 (tspow @ numeral 3) with Some v => v | None => Lf end.
Theorem tspow_3 : tspow @ numeral 3 ==> stp3. Proof. by_run19. Qed.

(** The naive tree is typed, at a type whose application to [Nat] is [Nat]. *)
Definition T_naive3 : Combination := Eval vm_compute in
  match runp 40 (infer OL @ naive3) with Some (Sm T) => T | _ => Lf end.
Theorem infer_naive3 : infer OL @ naive3 ==> Sm T_naive3 /\ tp OL @ T_naive3 @r Nat ==> Sm Nat.
Proof. split; by_run19. Qed.
