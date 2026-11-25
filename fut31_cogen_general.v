(** Probe 31 (Barry 2026-11-25: "yes, run the probe").
    Theorem cogen_correct of fut15_proj23.v fixes the type arguments of the
    running example (MB, MS, M3).  Here they are arbitrary mk_fun's. *)
From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows identifiers booleans functions fut_mix fut7_opt fut9_typed
  fut2_interp fut3_types fut11_walk fut11_ontology fut11_opt fut11_cwalk fut11_csound2 fut11_copt.
From BigStep Require Import fut15_spec fut15_proj1 fut15_proj23.
Set Default Proof Using "Type".

Definition cogen_gen (o U V S T : Combination) : Combination :=
  Fk (Fk (typed_spec @ o @r mk_fun T (Fun S (Fun U V))) (typed_spec @ o @r mk_fun S (Fun U V))) (typed_spec @ o @r mk_fun U V).

Theorem cogen_correct_general : forall o U V S T g I c s t d v, optimiser o ->
  cogen_gen o U V S T ==> g -> g @ I ==> c ->
  c @ s ==> t -> (t @ d ==> v <-> I @ s @r d ==> v).
Proof.
  intros o U V S T g I c s t d v Ho Hg HI Ht. unfold cogen_gen in Hg.
  destruct (appl_inv _ _ _ _ Hg) as [f [Hf H1]].
  destruct (apr_inv _ _ _ _ H1) as [pB [HpB H2]].
  destruct (appl_inv _ _ _ _ Hf) as [qA [HqA H3]].
  destruct (apr_inv _ _ _ _ H3) as [pS [HpS H4]].
  assert (HgA : typed_spec @ o @r mk_fun T (Fun S (Fun U V)) @r pS @r pB ==> g)
    by (eapply eval_appl; [eapply eval_appl; [exact HqA|exact H4]|exact H2]).
  apply (proj1 (typed_spec_correct o T (Fun S (Fun U V)) pS pB g I c Ho HgA)) in HI.
  pose proof (partial2 _ _ _ _ _ _ HpS HI) as HcS.
  apply (proj1 (typed_spec_correct o S (Fun U V) pB I c s t Ho HcS)) in Ht.
  exact (typed_spec_correct o U V I s t d v Ho (partial2 _ _ _ _ _ _ HpB Ht)).
Qed.

(** The running example is the instance. *)
Theorem cogen_correct_instance : forall o, cogen_e o = cogen_gen o Bool Bool Src IT.
Proof. reflexivity. Qed.

