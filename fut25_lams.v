(** * Probe 25: staged abstraction as a variant of bracket abstraction (Barry 2026-11-25:
    "Fig 28 is very bad. I don't want a new syntax. I was expecting a variant of Fig 5.")
    The clauses of [star], with one clause added in front for a match whose scrutinee does not
    mention the variable.  A match stays a match until it is compiled, so an enclosing
    abstraction can move into it too. *)
From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing functions fut5_mix fut5_power fut11_walk fut12_power fut21_pe fut24_stage.
Open Scope string_scope.

Definition K1s t := SApp (SVal 'K) t.
Definition Is := SApp (SApp (SVal Lf) (SApp (SVal Lf) (SVal 'K))) (SVal 'K).
Definition S2s u v := SApp (SApp (SVal Lf) (SApp (SVal Lf) u)) v.
Definition trs f0 f1 f2 := SApp (SApp (SVal Lf) (SApp (SApp (SVal Lf) f0) f1)) f2.
Definition isK1 (s : Sexp) : option Sexp := match s with SApp (SVal (Sm Lf)) t => Some t | _ => None end.
Definition isI (s : Sexp) : bool :=
  match s with SApp (SApp (SVal Lf) (SApp (SVal Lf) (SVal (Sm Lf)))) (SVal (Sm Lf)) => true | _ => false end.

(** [lams x s]: the staged abstraction of [x] in [s] (no [SLam] in [s]). *)
Fixpoint lams (fuel : nat) (x : string) (s : Sexp) : Sexp :=
  match fuel with 0 => s | S f =>
  match s with
  | SRef y => if String.eqb x y then Is else K1s (SRef y)
  | SVal c => K1s (SVal c)
  | SLam _ _ => s
  | SMatch n e0 m e1 a b e2 =>
      (* the clauses of star first; the match clause just before the default *)
      let P := lams f x (trs e0 (lams f m e1) (lams f a (lams f b e2))) in
      let Q := lams f x n in
      match isK1 P, isK1 Q with
      | Some p', Some q' => K1s (SApp p' q')
      | Some p', None => if isI Q then p' else
                         if occ x n then S2s P Q else SMatch n (lams f x e0) m (lams f x e1) a b (lams f x e2)
      | None, _ => if occ x n then S2s P Q else SMatch n (lams f x e0) m (lams f x e1) a b (lams f x e2)
      end
  | SApp p q =>
      let P := lams f x p in let Q := lams f x q in
      match isK1 P, isK1 Q with
      | Some p', Some q' => K1s (SApp p' q')
      | Some p', None => if isI Q then p' else S2s P Q
      | None, _ => S2s P Q
      end
  end end.

(** Remove every [SLam], innermost first. *)
Fixpoint norm (fuel : nat) (s : Sexp) : Sexp :=
  match s with
  | SLam x e => lams fuel x (norm fuel e)
  | SApp p q => SApp (norm fuel p) (norm fuel q)
  | SMatch n e0 m e1 a b e2 => SMatch (norm fuel n) (norm fuel e0) m (norm fuel e1) a b (norm fuel e2)
  | _ => s
  end.

(** A match compiles to a triage of its clauses, the pattern variables abstracted by [lams]. *)
Fixpoint toTerm (fuel : nat) (s : Sexp) : Term :=
  match fuel with 0 => Val Lf | S f =>
  match s with
  | SRef y => Ref y
  | SVal c => Val c
  | SApp p q => toTerm f p @@ toTerm f q
  | SMatch n e0 m e1 a b e2 =>
      ''triage[toTerm f e0, toTerm f (lams f m e1), toTerm f (lams f a (lams f b e2))] @@ toTerm f n
  | SLam _ _ => Val Lf
  end end.

Definition scomp (s : Sexp) : Term := toTerm 200 (norm 200 s).

(** The variant gives exactly the trees of fut24_stage.v. *)
Theorem scomp_power : to_tree (scomp power_src) = powerS_b. Proof. vm_compute; reflexivity. Qed.
Theorem scomp_upower : to_tree (scomp upower_src) = upowerS_b. Proof. vm_compute; reflexivity. Qed.
