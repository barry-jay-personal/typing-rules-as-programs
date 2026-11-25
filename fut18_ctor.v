(** * Futamura probe 18, part A: the constructor of function types in the light ontology.

    Barry (2026-11-24): "yes, run the general probe".  The lemmas of
    logic_typing.v for [mk_fun] at [fun_ontology], ported to the light
    ontology [OLont] of probe 16. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates data_types lists
  department lists_rt queries self_typing sums glam array_family gen_none paper_ontology fun_ontology logic_typing.
From BigStep Require Import fut11_ontology fut16_ontology.
Set Default Proof Using "Type".

Local Opaque equal decode_p get_l get_r get_s get_par is_concrete isK.
Local Notation OL := OLont.

Ltac not_optimL := let E := fresh in intro E; unfold optL_nm in E; cbn in E; discriminate E.

Lemma OL_mkfun : forall r, concreteb r = true -> OL @ Fk mkfun_nm r @r tp OL ==> Sm (mk_D r (tp OL)).
Proof.
  intros r Hr; unfold OLont; apply rows_f_miss; [reflexivity|].
  unfold OL_fam; apply alt_none; [apply optim_statrec_entry_miss; not_optimL|].
  apply alt_none; [apply PO_fam_miss_fun; right; reflexivity|].
  unfold fam_fun; apply alt_none; [apply fun_entry_miss, par_of_other; discriminate|].
  apply alt_some; [apply mkfun_entry_hit, Hr|unfold no_rows; eexists; evaluate].
Qed.

Section Ctor.
Variables A B : Combination.
Hypothesis HA : names_concrete A.
Hypothesis HB : names_concrete B.
Let Hc := code_pair_concrete A B HA HB.

Theorem type_app_mk_fun_L : forall C, tp OL @ C @r A ==> Sm B -> tp OL @ MkFun A B @r C ==> Sm (Fun A B).
Proof using HA HB.
  intros C H; eapply tp_abs; [apply OL_mkfun, Hc|].
  apply elim_of_fwd, ctor_elim_fwd, fun_guard_hit, H.
Qed.

Theorem infer_mk_fun_L : infer OL @ mk_fun A B ==> Sm (MkFun A B).
Proof using HA HB.
  eapply infer_tag; [apply name_concrete; [reflexivity|reflexivity|exact Hc]| |apply OL_mkfun, Hc|].
  - apply concrete_is_self_typed; rewrite concreteb_tagger; apply name_concrete; [reflexivity|reflexivity|exact Hc].
  - eapply app2; [apply guard_of_pair|]. pose proof (guard1_spec ('tagger[fun_tag (code A) (code B)]) ('tagger[fun_tag (code A) (code B)])) as G.
    destruct combination_eq_dec; [exact G|contradiction].
Qed.
End Ctor.
