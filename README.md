# Typing Rules Become Programs in Tree Calculus: Rocq development (v4.0)

This is the Rocq development that accompanies the research report
*Typing Rules Become Programs in Tree Calculus* by Barry Jay (2026),
included here as [`paper/typing-rules-become-programs.pdf`](paper/typing-rules-become-programs.pdf),
with an HTML version in [`paper/html/`](paper/html/). Versions 1.0, 2.0 and 3.0
(tags `v1.0`, `v2.0`, `v3.0`) accompany the earlier versions of the report.

Tree calculus can analyse programs, so its typing rules can be
programs: type inference (`infer`) and type application (`type_app`) are
programs of tree calculus. Concrete programs are their own types. Abstract
types are labels whose names are declared by an ontology, and type
parameters are passed as their codes. The development proves that
evaluation preserves typing for a sound ontology; types booleans, numbers,
options, sums and the empty type, lists, arrays, queries, updates and
general recursion; shows that `infer` has type `infer`; types functions by
abstract function types; treats algebraic identities between programs, such as the
commutativity of addition, as booleans, as values of an abstract type of
identities, and as types whose values are their proofs; shows that every
derivation of intuitionistic propositional logic over such identities gives
a typed expression that evaluates to a realizer of its proposition; and gives partial evaluation as a program that increases
extensional typing, and the Futamura projections typed by an abstract type
of optimisers.

## Changes since version 3.0

This version extends the logic from atoms without content to algebraic
identities between programs. Type application is unchanged.

- An identity `f =_A g` says that `f` and `g` agree at every value of `A`;
  the commutativity of addition is `plus =_{Nat*Nat} plus o swap`.
- Identities are handled in three ways: as boolean expressions decided by a
  prover program; as values of an abstract type of identities whose
  constructors are the proof rules; and as types, the proof types, whose
  values are their proofs. The proof rules are programs whose types compute
  the identities they prove (`comm_built_from_rules`).
- The proof types are the atoms of propositional logic, in one sound
  ontology with the function types (`combined_ontology_sound`), and every
  derivation still evaluates to a realizer (`derivation_evaluates_CO`).
- Figure 1 of the paper now ends with a proof of the commutativity of
  addition, typed without function types (`comm_without_function_types`),
  in place of the contrapositive.
- A name may now be any tree, so every tree has a concrete code, and the
  side conditions that a parameter be a type are gone.

The files `logic/r*.v` record the experiments in which the logic was built;
`meta/` and `vectors/` hold supporting results. Rocq names, not file names,
are the interface to the paper: every name the paper cites is defined in the
development, and can be found with `grep` or with `Locate` and `Search`.

## Building

The development builds with [Rocq](https://rocq-prover.org) 9.3 and its
standard library, and has no other dependencies.

```sh
./build.sh
```

This generates a `Makefile` from `_CoqProject` and runs `make`. The
logical library names are `BigStep` (the core), `Vec` (`vectors/`), `Meta`
(`meta/`) and `Reflect` (`logic/`). A full build takes about 55 minutes.

## Checking

The development has no `Admitted` proofs and no axioms. `Assumptions.v`,
the last file built, runs `Print Assumptions` on every Theorem of the
paper, in the order of the paper; each reports "Closed under the global context".

Every Theorem of the paper is a Rocq Theorem of the same name. Not every
Rocq Theorem appears in the paper. Other results that the paper relies on
are cited by name in the paper. The paper writes a program with
parameters in brackets, `f[x]`, where Rocq often builds it as
`'wait[f_body, x]`; the paper's `code[A]` is `code A`.

## Files

`_CoqProject` lists the 224 files in build order, then `Assumptions.v`.

A few names that the paper cites are defined in more than one file. The
paper means these:

| Name | File |
|---|---|
| `none` | `data_types.v` |
| `swap` | `department.v` |
| `se_prog` | `sums.v` |
| `add`, `mul`, `sub` | `scott_arithmetic.v` |
| `step_t` | `lists.v` (Section 7) and `queries_core.v` (Section 8) |
| `app_sound_all` | `soundness.v` |
| `neg_typed` | `functions.v` |
| `Pf`, `D_Pf` | `logic/r120.v` |
| `pe` | `fut21_pe.v` |
| `mk_fun_eval` | `fut15_spec.v` |

## Theorems of the paper

| No. | Section | Theorem |
|---|---|---|
| 1 | 2.1 | `eval_deterministic` |
| 2 | 3.1 | `infer_application` |
| 3 | 3.4 | `ept_by_typing` |
| 4 | 3.5 | `eval_iff_bounded` |
| 5 | 3.5 | `evaluation_preserves_typing` |
| 6 | 4.1 | `concrete_is_self_typed` |
| 7 | 4.1 | `concrete_type_unique_value` |
| 8 | 4.1 | `identity_polymorphic` |
| 9 | 4.2 | `plain_translation_concrete` |
| 10 | 4.2 | `sysF_normal_concrete` |
| 11 | 4.2 | `Z_preserves_concrete` |
| 12 | 4.2 | `concrete_is_Turing_complete` |
| 13 | 4.2 | `infer_self_typed` |
| 14 | 4.3 | `infer_expression_cdither_no_value` |
| 15 | 6 | `abstract_update_preserves_typing` |
| 16 | 6 | `infer_update_salary` |
| 17 | 6 | `salary_update_department_2025` |
| 18 | 7.1 | `minimisation_polymorphic` |
| 19 | 7.2 | `add_typed` |
| 20 | 7.2 | `mul_typed` |
| 21 | 7.2 | `minimise_is_odd` |
| 22 | 7.2 | `typed_mu_complete` |
| 23 | 7.3 | `append_polymorphic` |
| 24 | 7.3 | `infer_append_application` |
| 25 | 7.3 | `map_polymorphic` |
| 26 | 8.1 | `generic_query_application` |
| 27 | 8.2 | `rec_query_generic` |
| 28 | 8.3 | `infer_size` |
| 29 | 8.3 | `typed_equal_eval` |
| 30 | 8.3 | `typed_equal_polymorphic` |
| 31 | 8.4 | `type_app_zdither_no_value` |
| 32 | 8.4 | `dither_typed_no_value` |
| 33 | 8.5 | `count_employees_department_example` |
| 34 | 8.5 | `salary_bill_department_2025` |
| 35 | 8.5 | `paid_over_typed` |
| 36 | 8.5 | `paid_over_57_original` |
| 37 | 8.6 | `salary_update_polymorphic` |
| 38 | 9.2 | `array_append_polymorphic` |
| 39 | 9.2 | `infer_array_append_application` |
| 40 | 9.3 | `array_map_polymorphic` |
| 41 | 9.4 | `infer_matrix_mult_application` |
| 42 | 9.4 | `matrix_mult_refused` |
| 43 | 10 | `paper_evaluation_preserves_typing` |
| 44 | 10 | `paper_infer_self_typed` |
| 45 | 11.1 | `infer_lam` |
| 46 | 11.1 | `function_declaration_sound` |
| 47 | 11.1 | `fun_ontology_sound` |
| 48 | 11.1 | `salary_update_paid_at_least_57` |
| 49 | 11.2 | `infer_fix_function_upd` |
| 50 | 11.2 | `infer_minimisation_fn` |
| 51 | 12.1 | `infer_contrapositive` |
| 52 | 12.2 | `derivation_evaluates` |
| 53 | 12.2 | `bot_not_derivable` |
| 54 | 12.2 | `atom_not_derivable` |
| 55 | 12.3 | `semantic_equal_nat` |
| 56 | 12.5 | `Pf_logically_sound` |
| 57 | 12.6 | `derivation_evaluates_CO` |
| 58 | 13.1 | `opt_statrec_optimiser` |
| 59 | 13.2 | `cpe_specialiser` |
| 60 | 13.2 | `opt_statrec_all_sp3` |
| 61 | 13.3 | `pe_specialiser` |
| 62 | 13.3 | `opt_statrec_blockedS` |
| 63 | 13.4 | `pe_typed` |
| 64 | 13.4 | `opt_statrec_sound_optimiser` |
| 65 | 14.2 | `OptimiseL_app_inv` |
| 66 | 14.2 | `optim_statrec_sound_optimiser` |
| 67 | 14.3 | `typed_spec_correct` |
| 68 | 14.4 | `first_projection_general` |
| 69 | 14.4 | `second_projection_general` |
| 70 | 14.4 | `third_projection_general` |
| 71 | 14.4 | `cogen_correct_general` |
