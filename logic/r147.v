(** * r147 (2026-12-07): commutativity of addition built from rule programs.
    plus_commutes (r144) is a certificate checked by the guard.  Here the same
    identity is proved by an expression that applies the rule programs for
    induction and symmetry to proofs of the base and step cases:
      comm_expr = sym @ (indN @ (p_base '* p_step))
    It is typed in the combined ontology at  plus =_{N*N} plus o swap,  and
    evaluates to a proof of that identity. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r102 r103 r104 r108 r109 r110 r111 r115 r116 r119 r120 r121 r122 r123 r124 r132 r141 r144.
Open Scope string_scope.

Local Notation CO := combined_ontology.
Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged.

Definition indNF_prf : Combination := 'tagged[CtF2 tm_indN, indNF_nm].

(** The base and step cases, as proofs. *)
Definition J_base : Combination := EqJ sN (comp plusC (at0 zero)) 'I.
Definition J_step : Combination := EqJ (Fk sN sN) (comp plusC stepNm) (comp hS (withI plusC)).
Definition p_base : Combination := 'tagged[sg (crt pf_comm_base), Fk pf_nm J_base].
Definition p_step : Combination := 'tagged[sg (crt pf_comm_step), Fk pf_nm J_step].
Lemma base_check : chkS4 (crt pf_comm_base) = J_base. Proof. vm_compute. reflexivity. Qed.
Lemma step_check : chkS4 (crt pf_comm_step) = J_step. Proof. vm_compute. reflexivity. Qed.
Definition J_ind : Combination := EqJ (Fk sN sN) plusC plusP.
Definition comm_inner : Combination := Fk (Sm indNF_prf) (Sm (p_base '* p_step)).
Definition comm_expr : Combination := Fk (Sm symF_prf) comm_inner.

(** Typing, in any ontology that declares the proof types, symmetry and induction. *)
Section Gen.
Variable O : Combination.
Hypothesis HP : declares_Pf O.
Hypothesis HS : declares_Sg O.
Hypothesis Hsym : O @ symF_nm @r tp O ==> Sm D_symF.
Hypothesis Hind : O @ indNF_nm @r tp O ==> Sm D_indNF.

Lemma p_base_typed : infer O @ p_base ==> Sm (Pf J_base).
Proof. apply (Pf_intro_O O HP HS); [exact base_check|reflexivity]. Qed.
Lemma p_step_typed : infer O @ p_step ==> Sm (Pf J_step).
Proof. apply (Pf_intro_O O HP HS); [exact step_check|reflexivity]. Qed.
Lemma comm_value_typed : infer O @ plus_commutes ==> Sm (Pf J_plus_comm).
Proof. apply (Pf_intro_O O HP HS); [exact plus_comm_check|reflexivity]. Qed.

Lemma comm_expr_typed_O : infer_expression O @ comm_expr ==> Sm (Pf J_plus_comm).
Proof.
  eapply ie_fork; [apply ie_stem, (genF1_typed O HS _ _ Hsym)| |exact (symF_type O Hsym (Fk sN sN) plusC plusP eq_refl)].
  eapply ie_fork; [apply ie_stem, (genF2_typed O HS _ _ Hind)
    |apply ie_stem, pair_typed; [exact p_base_typed|exact p_step_typed]
    |exact (indNF_type O Hind sN plusC 'I hS eq_refl)].
Qed.
End Gen.

(** Its value, computed by the rule programs. *)
Definition ind_val : Combination :=
  'tagged[sg (sub (Fk (crt pf_comm_base) (Fk (crt pf_comm_step) Lf)) (extT4 tm_indN (L2 J_base J_step))),
          Fk pf_nm (chkH (L2 J_base J_step) (extT4 tm_indN (L2 J_base J_step)))].
Definition comm_val : Combination :=
  'tagged[sg (sub (Fk (sub (Fk (crt pf_comm_base) (Fk (crt pf_comm_step) Lf)) (extT4 tm_indN (L2 J_base J_step))) Lf)
                  (extT4 tm_sym (L1 (chkH (L2 J_base J_step) (extT4 tm_indN (L2 J_base J_step)))))),
          Fk pf_nm (chkH (L1 (chkH (L2 J_base J_step) (extT4 tm_indN (L2 J_base J_step))))
                         (extT4 tm_sym (L1 (chkH (L2 J_base J_step) (extT4 tm_indN (L2 J_base J_step))))))].

Lemma comm_expr_eval : comm_expr ==> comm_val.
Proof.
  unfold comm_expr, comm_inner.
  eapply eval_pair; [apply eval_val| |apply gen1F_eval].
  eapply eval_pair; [apply eval_val|apply eval_val|apply gen2F_eval].
Qed.

(** The value is a proof of commutativity: it is the certificate plus_commutes itself. *)
Lemma comm_val_is_plus_commutes : comm_val = plus_commutes.
Proof. vm_compute. reflexivity. Qed.

Lemma CO_symF : CO @ symF_nm @r tp CO ==> Sm D_symF. Proof. apply CO_row; reflexivity. Qed.
Lemma CO_indNF : CO @ indNF_nm @r tp CO ==> Sm D_indNF. Proof. apply CO_row; reflexivity. Qed.
Lemma PO6_symF' : proof_ontology6 @ symF_nm @r tp proof_ontology6 ==> Sm D_symF. Proof. apply PO6_row; reflexivity. Qed.
Lemma PO6_indNF' : proof_ontology6 @ indNF_nm @r tp proof_ontology6 ==> Sm D_indNF. Proof. apply PO6_row; reflexivity. Qed.

(** In the combined ontology: the expression is typed at the identity and evaluates to plus_commutes. *)
Theorem comm_built_from_rules : infer_expression CO @ comm_expr ==> Sm (Pf J_plus_comm) /\
  comm_expr ==> plus_commutes /\ infer CO @ plus_commutes ==> Sm (Pf J_plus_comm).
Proof.
  destruct CO_Pf_Sg as [HP HS].
  split; [exact (comm_expr_typed_O CO HP HS CO_symF CO_indNF)|].
  split; [rewrite <- comm_val_is_plus_commutes; exact comm_expr_eval|exact comm_proof_typed].
Qed.

(** Without function types: proof_ontology6 declares no function types, and types both. *)
Lemma comm_without_function_types : infer_expression proof_ontology6 @ comm_expr ==> Sm (Pf J_plus_comm) /\
  infer proof_ontology6 @ plus_commutes ==> Sm (Pf J_plus_comm).
Proof.
  destruct PO6_Pf_Sg as [HP HS].
  split; [exact (comm_expr_typed_O _ HP HS PO6_symF' PO6_indNF')|exact (comm_value_typed _ HP HS)].
Qed.

Print Assumptions comm_built_from_rules.
Print Assumptions comm_without_function_types.
