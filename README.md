# Typing Rules Become Programs in Tree Calculus: Rocq development (v3.0)

This is the Rocq development that accompanies the research report
*Typing Rules Become Programs in Tree Calculus* by Barry Jay (2026),
included here as [`paper/typing-rules-become-programs.pdf`](paper/typing-rules-become-programs.pdf),
with an HTML version in [`paper/html/`](paper/html/). Versions 1.0 and 2.0
(tags `v1.0`, `v2.0`) accompany the earlier versions of the report.

Tree calculus can analyse programs, so its typing rules can be
programs: type inference (`infer`) and type application (`type_app`) are
programs of tree calculus. Concrete programs are their own types. Abstract
types are labels whose names are declared by an ontology, and type
parameters are passed as their codes. The development proves that
evaluation preserves typing for a sound ontology; types booleans, numbers,
options, sums and the empty type, lists, arrays, queries, updates and
general recursion; shows that `infer` has type `infer`; types functions by
abstract function types; shows that every derivation of intuitionistic
propositional logic gives a typed expression that evaluates to a realizer of
its proposition; and gives partial evaluation as a program that increases
extensional typing, and the Futamura projections typed by an abstract type
of optimisers.

## Changes since version 2.0

This version replaces the section on typed tooling, which patched, measured
and optimised expressions, by an account of optimisation.

- An optimiser is a program `opt` such that `opt @ p ==> q` implies that `p`
  and `q` are extensionally equivalent. The optimiser `opt_statrec`, suited
  to programs defined by static recursion, computes the residual of the
  power function exactly.
- Partial evaluation is a concrete program, in curried (`cpe`) and
  uncurried (`pe`) forms, parameterised by an optimiser. Staged abstraction
  puts the case on a static argument before the abstraction over the
  dynamic one.
- A typed optimiser increases extensional typing: wherever the type of a
  program, applied to an argument type, gives a result type, so does the
  type of the optimised program, with the same result. `opt_statrec` is
  typed for every sound ontology, so partial evaluation with it increases
  extensional typing.
- The Futamura projections are computed both untyped, with
  `mix = cpe[opt_statrec]`, and typed, by a typed specialiser that takes an
  optimiser of the abstract type `Optimise` and a type argument.

Function types now come before the logic and serve both logic and
optimisation. The file names `fut*.v` record the experiments in which the
optimisation development was built.

## Building

The development builds with [Rocq](https://rocq-prover.org) 9.3 and its
standard library, and has no other dependencies.

```sh
./build.sh
```

This generates a `Makefile` from `_CoqProject` and runs `make`. The
logical library name is `BigStep`. A full build takes about 25 minutes.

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

`_CoqProject` lists the 130 files in build order, then `Assumptions.v`.

## Sections of the paper and the files they cite most

| Section | Title | Files |
|---|---|---|
| 1 | Introduction | `poly.v`, `matrices_rt.v`, `updates.v`, `logic_typing.v`, `salary_query_paper.v`, `updates_paper.v` |
| 2 | Tree Calculus | `tree.v`, `fut5_mix.v`, `booleans.v` |
| 3 | Typing Rules as Programs | `soundness.v`, `typing.v`, `identifiers.v`, `booleans.v`, `updates.v`, `lists_rt.v` |
| 4 | Concrete Types | `self_typing.v`, `divergence.v`, `system_f.v`, `typing.v`, `plain_translation.v`, `logic_typing.v` |
| 5 | Abstract Types | `sums.v`, `booleans.v`, `department.v`, `data_types.v`, `lists.v`, `numbers_rt.v` |
| 6 | Updates | `updates.v`, `department.v`, `generic_typings.v`, `cites_queries.v`, `updates_paper.v`, `functions.v` |
| 7 | Recursion | `scott_arithmetic.v`, `poly.v`, `lists_rt.v`, `typed_mu_rt.v`, `numbers_rt.v`, `cites_functions.v` |
| 8 | Queries | `size_queries.v`, `queries_core.v`, `dither_queries.v`, `updates_paper.v`, `queries.v`, `cites_queries.v` |
| 9 | Arrays | `matrices_rt.v`, `array_family.v`, `array_poly.v`, `rows.v` |
| 10 | A Sound Ontology | `paper_ontology.v`, `cites_queries.v`, `paper_names.v` |
| 11 | Functions | `functions.v`, `cites_functions.v`, `function_types_paper.v`, `generic_lambda.v`, `function_recursion_paper.v`, `numbers_paper.v` |
| 12 | Propositional Logic | `logic_paper.v`, `logic_typing.v`, `paper_ontology.v`, `fun_ontology.v`, `functions.v` |
| 13 | Partial Evaluation | `fut21_pe.v`, `fut29_lwalk_power.v`, `fut24_stage.v`, `fut16_hsound2.v`, `fut12_power.v`, `fut5_power.v` |
| 14 | Futamura Projections | `fut16_ontology.v`, `fut30_untyped.v`, `fut16_opt.v`, `fut18_general.v`, `fut28_one_member.v`, `functions.v` |
| A | The Leibniz Project | `cites_data.v` |

## Theorems of the paper

| No. | Section | Theorem | File |
|---|---|---|---|
| 1 | 2.1 | `eval_deterministic` | `tree.v` |
| 2 | 3.1 | `infer_application` | `paper_names.v` |
| 3 | 3.4 | `ept_by_typing` | `soundness.v` |
| 4 | 3.5 | `eval_iff_bounded` | `updates_paper.v` |
| 5 | 3.5 | `evaluation_preserves_typing` | `soundness.v` |
| 6 | 4.1 | `concrete_is_self_typed` | `typing.v` |
| 7 | 4.1 | `concrete_type_unique_value` | `self_typing.v` |
| 8 | 4.1 | `identity_polymorphic` | `self_typing.v` |
| 9 | 4.2 | `plain_translation_concrete` | `plain_translation.v` |
| 10 | 4.2 | `sysF_normal_concrete` | `system_f.v` |
| 11 | 4.2 | `Z_preserves_concrete` | `self_typing.v` |
| 12 | 4.2 | `concrete_is_Turing_complete` | `self_typing.v` |
| 13 | 4.2 | `infer_self_typed` | `self_typing.v` |
| 14 | 4.3 | `infer_expression_cdither_no_value` | `divergence.v` |
| 17 | 6 | `salary_update_department_2025` | `department.v` |
| 18 | 7.1 | `minimisation_polymorphic` | `poly.v` |
| 19 | 7.2 | `add_typed` | `poly.v` |
| 20 | 7.2 | `mul_typed` | `poly.v` |
| 21 | 7.2 | `minimise_is_odd` | `poly.v` |
| 22 | 7.2 | `typed_mu_complete` | `typed_mu_rt.v` |
| 23 | 7.3 | `append_polymorphic` | `poly.v` |
| 24 | 7.3 | `infer_append_application` | `poly.v` |
| 25 | 7.3 | `map_polymorphic` | `poly.v` |
| 26 | 8.1 | `generic_query_application` | `size_queries.v` |
| 27 | 8.2 | `rec_query_generic` | `size_queries.v` |
| 28 | 8.3 | `infer_size` | `size_queries.v` |
| 29 | 8.3 | `typed_equal_eval` | `equality_queries.v` |
| 30 | 8.3 | `typed_equal_polymorphic` | `equality_queries.v` |
| 31 | 8.4 | `type_app_zdither_no_value` | `dither_queries.v` |
| 32 | 8.4 | `dither_typed_no_value` | `dither_queries.v` |
| 33 | 8.5 | `count_employees_department_example` | `paper_names.v` |
| 34 | 8.5 | `salary_bill_department_2025` | `paper_names.v` |
| 35 | 8.5 | `paid_over_typed` | `updates_paper.v` |
| 36 | 8.5 | `paid_over_57_original` | `updates_paper.v` |
| 37 | 8.6 | `salary_update_polymorphic` | `salary_query_paper.v` |
| 38 | 9.2 | `array_append_polymorphic` | `array_poly.v` |
| 39 | 9.2 | `infer_array_append_application` | `array_poly.v` |
| 40 | 9.3 | `array_map_polymorphic` | `array_poly.v` |
| 41 | 9.4 | `infer_matrix_mult_application` | `matrices_rt.v` |
| 42 | 9.4 | `matrix_mult_refused` | `matrices_rt.v` |
| 43 | 10 | `paper_evaluation_preserves_typing` | `paper_names.v` |
| 44 | 10 | `paper_infer_self_typed` | `paper_ontology.v` |
| 45 | 11.1 | `infer_lam` | `logic_typing.v` |
| 46 | 11.1 | `function_declaration_sound` | `paper_names.v` |
| 47 | 11.1 | `fun_ontology_sound` | `fun_ontology.v` |
| 48 | 11.1 | `salary_update_paid_at_least_57` | `salary_lambda_paper.v` |
| 49 | 11.2 | `infer_fix_function_upd` | `function_recursion_paper.v` |
| 50 | 11.2 | `infer_minimisation_fn` | `function_types_paper.v` |
| 51 | 12.1 | `infer_contrapositive` | `logic_typing.v` |
| 52 | 12.2 | `derivation_evaluates` | `logic_typing.v` |
| 53 | 12.2 | `bot_not_derivable` | `logic_paper.v` |
| 54 | 12.2 | `atom_not_derivable` | `logic_paper.v` |
| 55 | 13.1 | `opt_statrec_optimiser` | `fut16_hsound2.v` |
| 56 | 13.2 | `cpe_specialiser` | `fut21_pe.v` |
| 57 | 13.2 | `opt_statrec_all_sp3` | `fut21_residual.v` |
| 58 | 13.3 | `pe_specialiser` | `fut21_pe.v` |
| 59 | 13.3 | `opt_statrec_blockedS` | `fut29_lwalk_power.v` |
| 60 | 13.4 | `pe_typed` | `fut21_pe.v` |
| 61 | 13.4 | `opt_statrec_sound_optimiser` | `fut16_hsound2.v` |
| 62 | 14.2 | `OptimiseL_app_inv` | `fut16_ontology.v` |
| 63 | 14.2 | `optim_statrec_sound_optimiser` | `fut16_opt.v` |
| 64 | 14.3 | `typed_spec_correct` | `fut15_spec.v` |
| 65 | 14.4 | `first_projection_general` | `fut18_general.v` |
| 66 | 14.4 | `second_projection_general` | `fut18_general.v` |
| 67 | 14.4 | `third_projection_general` | `fut18_general.v` |
| 68 | 14.4 | `cogen_correct_general` | `fut31_cogen_general.v` |

