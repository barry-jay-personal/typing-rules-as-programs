(** * Futamura probe 1, part C: the three projections, typed.

    The interpreter runs boolean formulas in one variable.  A formula is
    a tree: [Lf] is the variable, [Sm e] is [not e], [Fk e1 e2] is
    [e1 and e2].  Booleans are the concrete selectors [K] (true) and
    [KI] (false).

    [interp] holds each recursive call in a [wait], so that
    [interp @ e] is computed cheaply and the interpretation happens at
    each use:

      interp @ Lf        = I
      interp @ (Sm e)    = wait2[not_step, interp, e]       not_step r e x = r e x @ KI @ K
      interp @ (Fk e1 e2) = wait3[and_step, interp, e1, e2] and_step r e1 e2 x = r e1 x @ (r e2 x) @ KI

    The projections, with [mix] from part B and [c @ p = mix o p]
    ([app_e f e] applies [f] to the value of the expression [e]):

      target   = mix @ (interp @ source)
      compiler = mix @ (mix o interp)
      cogen    = mix @ (mix o c)

    Everything here is concrete, so self-typed: each projection is its own
    type, and type application computes it as evaluation does. *)

From Stdlib Require Import String List Bool Lia Arith NArith.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates data_types lists department lists_rt queries self_typing paper_ontology size_queries updates_paper fut_count fut_mix.
Open Scope string_scope.
Set Default Proof Using "Type".

Local Notation PO := paper_ontology.

Ltac by_runC := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** ** The interpreter *)

Definition not_step : Combination := Eval cbv in to_tree
  (star "r" (star "e" (star "x" (Ref "r" @@ Ref "e" @@ Ref "x" @@ Val 'KI @@ Val 'K)))).
Definition and_step : Combination := Eval cbv in to_tree
  (star "r" (star "e1" (star "e2" (star "x"
    (Ref "r" @@ Ref "e1" @@ Ref "x" @@ (Ref "r" @@ Ref "e2" @@ Ref "x") @@ Val 'KI))))).

Definition interp_b : Combination := Eval cbn -[not_step and_step] in to_tree
  (star "r" (star "e"
    (''triage[Val 'I,
              star "e1" (''wait2[Val not_step, Ref "r", Ref "e1"]),
              star "e1" (star "e2" (''S2[''S2[''S2[''S2[''K1 (Val and_step), ''K1 (Ref "r")], ''K1 (Ref "e1")], ''K1 (Ref "e2")], ''I]))]
       @@ Ref "e"))).

Definition interp : Combination := Z interp_b.

(** A source formula: [(not x and x) and not (not x and not (not x))]. *)
Definition vx : Combination := Lf.
Definition fnot (e : Combination) : Combination := Sm e.
Definition fand (e1 e2 : Combination) : Combination := Fk e1 e2.
Definition source : Combination := fand (fand (fnot vx) vx) (fnot (fand (fnot vx) (fnot (fnot vx)))).

Definition tru : Combination := 'K.
Definition fls : Combination := 'KI.

Example interp_source_tru : interp @ source @r tru ==> fls. Proof. by_runC. Qed.
Example interp_source_fls : interp @ source @r fls ==> fls. Proof. by_runC. Qed.
Definition source2 : Combination := fnot (fand (fnot vx) (fnot (fnot vx))).
(** A small source, for typing by computation (type application runs mix
    through the type-application program, about a thousand times slower). *)
Definition source_s : Combination := fnot (fnot vx).
Example interp_source2_tru : interp @ source2 @r tru ==> tru. Proof. by_runC. Qed.
Example interp_source2_fls : interp @ source2 @r fls ==> tru. Proof. by_runC. Qed.

(** ** The projections *)

Definition program_of (e : Combination) : Combination :=
  match runp 40 e with Some v => v | None => Lf end.

Definition c_gen : Combination := Sm (Sm ('K1 mix)).        (* c_gen @ p = mix o p *)
Lemma c_gen_eval : forall p, c_gen @ p ==> mix 'C p. Proof. intros; unfold c_gen; evaluate. Qed.

(** [mix @@ e] applies [mix] to the value of the expression [e]. *)
Definition app_e (f e : Combination) : Combination := Fk (Sm f) e.

Definition target : Combination := Eval vm_compute in program_of (app_e mix (interp @ source)).
Definition compiler : Combination := Eval vm_compute in program_of (mix @ (mix 'C interp)).
Definition cogen : Combination := Eval vm_compute in program_of (mix @ (mix 'C c_gen)).

Theorem target_eval : app_e mix (interp @ source) ==> target. Proof. by_runC. Qed.
Theorem compiler_eval : mix @ (mix 'C interp) ==> compiler. Proof. by_runC. Qed.
Theorem cogen_eval : mix @ (mix 'C c_gen) ==> cogen. Proof. by_runC. Qed.

(** mix did work on the first projection, and none on the other two. *)
Example target_differs : target <> program_of (interp @ source). Proof. vm_compute; discriminate. Qed.
Example compiler_is_composition : compiler = mix 'C interp. Proof. vm_compute; reflexivity. Qed.
Example cogen_is_composition : cogen = mix 'C c_gen. Proof. vm_compute; reflexivity. Qed.

(** The projection equations, by evaluation. *)
Theorem compiler_source : compiler @ source ==> target. Proof. by_runC. Qed.
Theorem cogen_interp : cogen @ interp ==> compiler. Proof. by_runC. Qed.
Theorem cogen_interp_source : (cogen @ interp) @r source ==> target. Proof. by_runC. Qed.

Definition target_s : Combination := Eval vm_compute in program_of (app_e mix (interp @ source_s)).
Theorem target_s_eval : app_e mix (interp @ source_s) ==> target_s. Proof. by_runC. Qed.
Theorem compiler_source_s : compiler @ source_s ==> target_s. Proof. by_runC. Qed.
Theorem target_s_concrete : concreteb target_s = true. Proof. vm_compute; reflexivity. Qed.
(** The target of [not (not x)] applies [x] to [KI], [K], then [KI], [K]:
    no interpretation is left. *)
Example target_s_shape : target_s = 'S2['S2['KI '* 'K, 'K1 'KI], 'K1 'K]. Proof. vm_compute; reflexivity. Qed.
Example target_s_tru : target_s @ tru ==> tru. Proof. by_runC. Qed.
Example target_s_fls : target_s @ fls ==> fls. Proof. by_runC. Qed.

(** The target computes what the interpreter computes, on both inputs. *)
Example target_tru : target @ tru ==> fls. Proof. by_runC. Qed.
Example target_fls : target @ fls ==> fls. Proof. by_runC. Qed.

(** ** Typings at paper_ontology *)

Theorem interp_concrete : concreteb interp = true. Proof. vm_compute; reflexivity. Qed.
Theorem target_concrete : concreteb target = true. Proof. vm_compute; reflexivity. Qed.
Theorem compiler_concrete : concreteb compiler = true. Proof. vm_compute; reflexivity. Qed.
Theorem cogen_concrete : concreteb cogen = true. Proof. vm_compute; reflexivity. Qed.

Theorem target_typed : infer PO @ target ==> Sm target. Proof. apply concrete_is_self_typed, target_concrete. Qed.
Theorem compiler_typed : infer PO @ compiler ==> Sm compiler. Proof. apply concrete_is_self_typed, compiler_concrete. Qed.
Theorem cogen_typed : infer PO @ cogen ==> Sm cogen. Proof. apply concrete_is_self_typed, cogen_concrete. Qed.

(** ** Measurements *)

Compute (steps_of (interp @ source), steps_of (app_e mix (interp @ source))).
Compute (steps_of (program_of (interp @ source) @ tru), steps_of (target @ tru)).
Compute (steps_of (program_of (interp @ source) @ fls), steps_of (target @ fls)).
Compute (tree_size (program_of (interp @ source)), tree_size target, tree_size compiler, tree_size cogen).
