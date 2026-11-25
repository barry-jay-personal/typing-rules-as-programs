(** * Futamura probe 18, part B: the projections at any function type and any interpreter. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions logic_typing
  fut3_types fut15_spec fut16_ontology.
From BigStep Require Import fut18_ctor.
Set Default Proof Using "Type".

Local Notation OL := OLont.

Lemma infer_spec_L : infer OL @ typed_spec ==> Sm typed_spec. Proof. apply concrete_is_self_typed, typed_spec_concrete. Qed.

Ltac nc := first [assumption | (apply names_concrete_Fun; nc)].

Ltac tpx := first
  [ eassumption | apply OptimiseL_app_Fun
  | (apply type_app_mk_fun_L; [nc|nc|tpx])
  | apply tp_K1_fwd | apply tp_leaf_fwd | (apply tp_stem; reflexivity)
  | (eapply tp_S2_fwd; [first [reflexivity | apply label_of_stem_right] | tpx | tpx | tpx]) ].

Section First.
Variables o I s T S P U V : Combination.
Hypothesis Ho : infer OL @ o ==> Sm OptimiseL.
Hypothesis HI : infer OL @ I ==> Sm T.
Hypothesis Hs : infer OL @ s ==> Sm S.
Hypothesis HP : tp OL @ T @r S ==> Sm P.
Hypothesis HV : tp OL @ P @r U ==> Sm V.
Hypothesis HnU : names_concrete U.
Hypothesis HnV : names_concrete V.

Theorem first_projection_general : infer_expression OL @ (typed_spec @ o @r mk_fun U V @r I @r s) ==> Sm (Fun U V).
Proof using Ho HI Hs HP HV HnU HnV.
  eapply ie_fork; [eapply ie_fork; [eapply ie_fork; [eapply ie_fork; [apply ie_stem, infer_spec_L|apply ie_stem, Ho|tpx]
    |apply ie_stem, infer_mk_fun_L; nc|tpx]|apply ie_stem, HI|tpx]|apply ie_stem, Hs|tpx].
Qed.

Ltac typed_spec_m := eapply ie_fork; [eapply ie_fork; [apply ie_stem, infer_spec_L|apply ie_stem, Ho|tpx]|apply ie_stem, infer_mk_fun_L; nc|tpx].

Hypothesis HnS : names_concrete S.

Theorem second_projection_general :
  infer_expression OL @ (Fk (typed_spec @ o @r mk_fun S (Fun U V)) (typed_spec @ o @r mk_fun U V) @r I) ==> Sm (Fun S (Fun U V)).
Proof using Ho HI HP HV HnU HnV HnS.
  eapply ie_fork; [eapply ie_fork; [typed_spec_m|typed_spec_m|tpx]|apply ie_stem, HI|tpx].
Qed.

Hypothesis HnT : names_concrete T.

Theorem third_projection_general :
  infer_expression OL @ (Fk (Fk (typed_spec @ o @r mk_fun T (Fun S (Fun U V))) (typed_spec @ o @r mk_fun S (Fun U V))) (typed_spec @ o @r mk_fun U V))
    ==> Sm (Fun T (Fun S (Fun U V))).
Proof using Ho HP HV HnU HnV HnS HnT.
  eapply ie_fork; [eapply ie_fork; [typed_spec_m|typed_spec_m|tpx]|typed_spec_m|tpx].
Qed.
End First.
