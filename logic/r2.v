(** * r2 (2026-12-02): semantic_equal as a tree-calculus program.
    se_prog @ e1 @ e2 evaluates to tt when the specification of r1 would
    answer true (it may diverge where the specification runs out of fuel). *)
From Stdlib Require Import String List Bool Arith Lia.
From BigStep Require Import tree typing soundness booleans department.
From Meta Require m19.
From Reflect Require Import r1.
Import ListNotations.
Open Scope string_scope.

(** Tree builders and projections. *)
Definition Fkt (x y : Term) : Term := Val Lf @@ x @@ y.
Definition Smt (x : Term) : Term := Val Lf @@ x.
(** a lazy conditional on the result of equal (K or KI) *)
Definition cond (c t e : Term) : Term :=
  ''triage[Val Lf, star "_c" t, star "_a" (star "_b" e)] @@ c.
Definition lft : Combination := Eval vm_compute in to_tree (''triage[Val Lf, star "x" (Ref "x"), star "x" (star "y" (Ref "x"))]).
Definition rgt : Combination := Eval vm_compute in to_tree (''triage[Val Lf, star "x" (Ref "x"), star "x" (star "y" (Ref "y"))]).

(** norm e: S (K a) I = a and S (K I) a = a, at the top. *)
Definition norm_p : Combination := Eval cbn -[equal] in to_tree
  (star "e"
    (''triage[Val Lf, star "x" (Ref "e"),
              star "x" (star "i"
                (''triage[Ref "e",
                          star "y" (''triage[Ref "e", star "z" (Ref "e"),
                                             star "l" (star "a"
                                               (''triage[cond (op equal @@ Ref "i" @@ Val 'I) (Ref "a")
                                                           (cond (op equal @@ Ref "a" @@ Val 'I) (Ref "i") (Ref "e")),
                                                         star "_s" (Ref "e"),
                                                         star "_p" (star "_q" (Ref "e"))]
                                                  @@ Ref "l"))] @@ Ref "y"),
                          star "_u" (star "_v" (Ref "e"))] @@ Ref "x"))]
      @@ Ref "e")).

(** rec u s, rebuilt from u and s. *)
Definition mkrec_t (u s : Term) : Term :=
  Fkt (Smt (Fkt (Smt (Fkt (Val (Sm ('K1 m19.natrec))) (Fkt (Val Lf) u))) (Fkt (Val Lf) s))) (Val 'I).

(** A lazy conditional on a K/KI test: each branch is abstracted over the
    free names vs, selected, and only then applied to them (as in dta.v). *)
Definition stars (vs : list string) (t : Term) : Term := fold_right star t vs.
Definition refs (h : Term) (vs : list string) : Term := fold_left (fun acc v => acc @@ Ref v) vs h.
Definition ifz (vs : list string) (c a b : Term) : Term := refs (c @@ stars vs a @@ stars vs b) vs.

(** The prover. *)
Definition se_body : Combination := Eval cbn -[equal norm_p lft rgt m19.natrec m19.sucp zero tt ff] in to_tree
  (star "self" (star "e1" (star "e2"
    ((star "a" (star "b"
        (ifz ["self"; "a"; "b"] (op equal @@ Ref "a" @@ Ref "b") (Val tt)
          ((star "u" (star "s"
              (ifz ["self"; "a"; "b"; "u"; "s"] (op equal @@ Ref "b" @@ mkrec_t (Ref "u") (Ref "s"))
                 (ifz ["self"; "a"; "s"] (op equal @@ (Ref "a" @@ Val zero) @@ Ref "u")
                    (Ref "self" @@ Fkt (Smt (Fkt (Val Lf) (Ref "a"))) (Val m19.sucp) @@ Fkt (Smt (Ref "s")) (Ref "a"))
                    (Val ff))
                 (Val ff))))
           @@ (op rgt @@ (op rgt @@ (op lft @@ (op lft @@ (op lft @@ (op lft @@ Ref "b"))))))
           @@ (op rgt @@ (op rgt @@ (op lft @@ (op lft @@ Ref "b"))))))))
     @@ (op norm_p @@ Ref "e1") @@ (op norm_p @@ Ref "e2"))))).
Definition se_prog : Combination := Z se_body.

Time Eval vm_compute in tree_size se_prog.
Time Eval vm_compute in (match runp 3000 (se_prog @ m19.sucp @r m19.sucp) with Some v => ceq v tt | None => false end).
Example se_plus0 : runp 3000 (se_prog @ 'I @r plus0) = Some tt.
Proof. Time vm_compute. reflexivity. Qed.
Example se_plus0_succ : runp 3000 (se_prog @ m19.sucp @r plus0) = Some ff.
Proof. Time vm_compute. reflexivity. Qed.
