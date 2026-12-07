(** * Vectors: replicate at an index and at a numeral, in the companion (src_type40).
    rep_idx @ (c * (x * k)), k an index (Lf, Sm Lf, ...), builds k copies of x;
    rep_num @ (c * (x * k)), k a numeral, does the same by eliminating k:
      zero @ (u * f) = u,  succ m @ (u * f) = f @ m. *)
From Stdlib Require Import String List.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions data_types self_typing paper_ontology array_family array_poly department.
Open Scope string_scope.
Local Notation PO := paper_ontology.

Definition rep_idx_term : Term :=
  let t := Ref "t" in
  let c := Val 'fst @@ t in
  let x := Val 'fst @@ (Val 'snd @@ t) in
  let k := Val 'snd @@ (Val 'snd @@ t) in
  star "self" (star "t"
    (''triage[op gen_empty @@ c,
              star "j" (op gen_prepend @@ (c ''* (x ''* (Ref "self" @@ (c ''* (x ''* Ref "j")))))),
              star "a" (star "b" (Val 'KI))] @@ k)).
Definition rep_idx_body : Combination := Eval cbn -[gen_prepend gen_empty] in to_tree rep_idx_term.
Definition rep_idx : Combination := Z rep_idx_body.

Definition rep_num_term : Term :=
  let t := Ref "t" in
  let c := Val 'fst @@ t in
  let x := Val 'fst @@ (Val 'snd @@ t) in
  let k := Val 'snd @@ (Val 'snd @@ t) in
  star "self" (star "t"
    (k @@ ((op gen_empty @@ c) ''* (star "m"
       (op gen_prepend @@ (c ''* (x ''* (Ref "self" @@ (c ''* (x ''* Ref "m")))))))))).
Definition rep_num_body : Combination := Eval cbn -[gen_prepend gen_empty] in to_tree rep_num_term.
Definition rep_num : Combination := Z rep_num_body.

Definition arg (k : Combination) := code Nat '* (zero '* k).
Definition ty (e : Combination) := runp 400 (infer_expression PO @ e).

Definition eqb (a b : Combination) : bool := if combination_eq_dec a b then true else false.
Definition is_ty (o : option Combination) (T : Combination) : string :=
  match o with Some (Sm U) => if combination_eq_dec U T then "typed as expected" else "typed otherwise" | Some Lf => "refused" | Some _ => "other" | None => "no answer" end.
Definition a2 := prepend Nat (idx 1) zero (prepend Nat (idx 0) zero (empty Nat)).
(** evaluation: both build the same array *)
Eval vm_compute in (match runp 400 (rep_idx @ arg (idx 2)), runp 400 (rep_num @ arg (numeral 2)) with
  | Some a, Some b => (eqb a a2, eqb b a2) | _, _ => (false, false) end).
(** typing *)
Eval vm_compute in (is_ty (ty (rep_idx @ arg (idx 0))) (Array Nat (idx 0)),
                    is_ty (ty (rep_idx @ arg (idx 1))) (Array Nat (idx 1)),
                    is_ty (ty (rep_idx @ arg (idx 2))) (Array Nat (idx 2))).
(** rep_num typed by the old inference does not finish (checked 2026-11-29, > 9 minutes even at numeral 0). *)
