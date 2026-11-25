(** * Probe 24: staged abstraction (Barry 2026-11-25: "Define a new version of abstraction in #13
    without changing what comes before.").
    A source language with lambda and match.  Staged compilation pushes pending abstractions
    into the clauses of a match whose scrutinee does not mention them:
      lambda^s x. match n with | 1 => e0 | m+1 => e1 | a*b => e2 end
        = match n with | 1 => lambda^s x. e0 | m+1 => lambda^s x. e1 | a*b => lambda^s x. e2 end. *)
From Stdlib Require Import String List Bool.
Import ListNotations.
From BigStep Require Import tree typing functions fut5_mix fut5_power fut11_walk fut12_power fut21_pe.
Open Scope string_scope.

Inductive Sexp : Set :=
| SRef : string -> Sexp
| SVal : Combination -> Sexp
| SApp : Sexp -> Sexp -> Sexp
| SLam : string -> Sexp -> Sexp
| SMatch : Sexp -> Sexp -> string -> Sexp -> string -> string -> Sexp -> Sexp.

Fixpoint occ (x : string) (s : Sexp) : bool :=
  match s with
  | SRef y => String.eqb x y
  | SVal _ => false
  | SApp a b => occ x a || occ x b
  | SLam y e => if String.eqb x y then false else occ x e
  | SMatch n e0 m e1 a b e2 => occ x n || occ x e0
      || (if String.eqb x m then false else occ x e1)
      || (if String.eqb x a || String.eqb x b then false else occ x e2)
  end.

Definition stars (xs : list string) (t : Term) : Term := fold_right star t xs.

(** [split_float n xs]: the longest suffix of the pending variables none of which occurs in [n]. *)
Fixpoint split_float (n : Sexp) (xs : list string) : list string * list string :=
  match xs with
  | [] => ([], [])
  | x :: r => let (o, i) := split_float n r in
              if occ x n || negb (match o with [] => true | _ => false end)
              then (x :: o, i) else ([], x :: i)
  end.

(** Plain compilation (bracket abstraction, as Section 2) and staged compilation.
    In the staged compilation the pattern variables of a clause are abstracted by the staged
    abstraction too, outside the abstractions moved into the clause. *)
Fixpoint comp (staged : bool) (pend : list string) (s : Sexp) : Term :=
  match s with
  | SLam x e => comp staged (pend ++ [x]) e
  | SMatch n e0 m e1 a b e2 =>
      let (outer, inner) := if staged then split_float n pend else (pend, []) in
      stars outer (''triage[comp staged inner e0, comp staged (if staged then m :: inner else [m]) e1,
                            comp staged (if staged then a :: b :: inner else [a; b]) e2] @@ comp staged nil n)
  | SRef y => stars pend (Ref y)
  | SVal c => stars pend (Val c)
  | SApp f g => stars pend (comp staged nil f @@ comp staged nil g)
  end.

(** power @ n @ x = match n with | 1 => x | m+1 => mult @ (power @ m @ x) @ x end, unstaged in the source. *)
Definition power_src : Sexp :=
  SLam "r" (SLam "n" (SLam "x"
    (SMatch (SRef "n") (SRef "x")
            "m" (SApp (SApp (SVal mult) (SApp (SApp (SRef "r") (SRef "m")) (SRef "x"))) (SRef "x"))
            "a" "b" (SVal Lf)))).

Definition powerP_b : Combination := Eval cbn -[mult] in to_tree (comp false nil power_src).
Definition powerP : Combination := Z powerP_b.
Definition powerS_b : Combination := Eval cbn -[mult] in to_tree (comp true nil power_src).
Definition powerS : Combination := Z powerS_b.

(** Uncurried: power @ p = p @ h, h @ n @ x = match n with ... power @ (m*x) ... *)
Definition upower_src : Sexp :=
  SLam "r" (SLam "p" (SApp (SRef "p") (SLam "n" (SLam "x"
    (SMatch (SRef "n") (SRef "x")
            "m" (SApp (SApp (SVal mult) (SApp (SRef "r") (SApp (SApp (SVal pair_comb) (SRef "m")) (SRef "x")))) (SRef "x"))
            "a" "b" (SVal Lf)))))).
Definition upowerP_b : Combination := Eval cbn -[mult pair_comb] in to_tree (comp false nil upower_src).
Definition upowerP : Combination := Z upowerP_b.
Definition upowerS_b : Combination := Eval cbn -[mult pair_comb] in to_tree (comp true nil upower_src).
Definition upowerS : Combination := Z upowerS_b.

Ltac by_run24 := apply (runp_sound 60); vm_compute; reflexivity.
Definition eqt a b := if combination_eq_dec a b then true else false.

(** Both compilations compute power. *)
Theorem powerP_3_2 : powerP @ unum 3 @r unum 2 ==> unum 8. Proof. by_run24. Qed.
Theorem powerS_3_2 : powerS @ unum 3 @r unum 2 ==> unum 8. Proof. by_run24. Qed.
Theorem upowerS_3_2 : upowerS @ (unum 3 '* unum 2) ==> unum 8. Proof. by_run24. Qed.

(** Staged abstraction makes partial evaluation succeed, curried and uncurried. *)
Theorem cpe_branch_statrec_powerS : cpe (branch_statrec R_mix3) @ powerS @r unum 3 ==> residual. Proof. by_run24. Qed.
Theorem branch_statrec_blockedS : branch_statrec R_mix3 @ 'S2['K1 upowerS, pairv (unum 3)] ==> residual. Proof. by_run24. Qed.
Theorem pe_branch_statrec_upowerS : pe (branch_statrec R_mix3) @ upowerS @r unum 3 ==> residual.
Proof. apply pe_iff, branch_statrec_blockedS. Qed.

(** Plain abstraction does not. *)
Definition cpP := Eval vm_compute in match runp 60 (cpe (branch_statrec R_mix3) @ powerP @r unum 3) with Some v => v | None => Lf end.
Definition wbP := Eval vm_compute in match runp 60 (branch_statrec R_mix3 @ 'S2['K1 upowerP, pairv (unum 3)]) with Some v => v | None => Lf end.
Theorem cpe_branch_statrec_powerP : cpe (branch_statrec R_mix3) @ powerP @r unum 3 ==> cpP. Proof. by_run24. Qed.
Theorem branch_statrec_blockedP : branch_statrec R_mix3 @ 'S2['K1 upowerP, pairv (unum 3)] ==> wbP. Proof. by_run24. Qed.
Theorem plain_not_residual : eqt cpP residual = false /\ eqt wbP residual = false /\
  tree_size cpP = 681 /\ tree_size wbP = 811 /\ tree_size residual = 428.
Proof. vm_compute; repeat split. Qed.

(** Figure lines (2026-11-25). *)
Theorem powerS_3 : powerS @ unum 3 ==> sp3. Proof. by_run24. Qed.
Definition hS : Combination := Eval vm_compute in
  match runp 40 (upowerS_b @ upowerS) with Some (Fk (Sm _) (Fk Lf h)) => h | _ => Lf end.
Theorem upowerS_unfold : upowerS_b @ upowerS ==> 'S2['I, 'K1 hS]. Proof. by_run24. Qed.
Theorem hS_3 : hS @ unum 3 ==> 'S2['S2['K1 mult, 'S2['K1 upowerS, pairv (unum 2)]], 'I]. Proof. by_run24. Qed.
Theorem branch_statrec_mix2_blockedS : branch_statrec R_mix2 @ 'S2['K1 upowerS, pairv (unum 3)] ==> 'S2['K1 upowerS, pairv (unum 3)].
Proof. by_run24. Qed.
