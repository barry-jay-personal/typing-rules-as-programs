(** * r102 (2026-12-04): the examples re-proved with r101's checker chkS'
    (no runs, no fuel, valid sorts only).
    - x + 0 is redefined with recN:  plusP (n, y) = n + y  by recursion on n at
      sort N * N, and  plus0N = plusP o (I, K zero);  x = x + 0 is proved by indN
      at N * U and brought back to N through  x |-> (x, ()).
    - the instance at 1 and not (not b) = b as in r100;
    - refusals. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness booleans department.
From BigStep Require lists identifiers functions.
From Meta Require m19.
From Reflect Require Import r1 r92 r97 r98 r99 r100 r101.
Open Scope string_scope.
From Stdlib Require Import NArith.

(** induction on numbers, base and step closed by normal forms *)
Definition by_indN (k : nat) (p f h : Combination) : pf :=
  p_indN (norm k p (comp f (at0 zero))) (p_eqn k (Fk sN p) (comp f stepNm) (comp h (withI f))).

(** ** x = x + 0 *)
Definition plusP : Combination := recN 'I (comp m19.sucp 'snd).        (* N * N -> N *)
Definition plus0N : Combination := comp plusP (pr 'I ('K1 zero)).      (* N -> N *)
Definition hS : Combination := comp m19.sucp 'snd.
Definition pf_x0_U : pf := ptr (by_indN 60 sU 'fst hS) (p_sym (by_indN 60 sU (comp plus0N 'fst) hS)).
Definition pf_x0' : pf := p_via 60 sN pf_x0_U (pr 'I ('K1 Lf)) 'I plus0N.
Definition cert_x0' : Combination := crt pf_x0'.
Lemma cert_x0'_check : chkS' cert_x0' = EqJ sN 'I plus0N.
Proof. vm_compute. reflexivity. Qed.
Theorem x_eq_x_plus_0 : agreeS sN 'I plus0N.
Proof. exact (proj1 (chkS'_agree _ _ _ _ cert_x0'_check)). Qed.

(** ** The instance at 1 *)
Definition pf_x0'_at1 : pf :=
  match tinf fuelT sU one_map with Some t => p_pre pf_x0' t | None => p_refl sU Lf end.
Lemma cert_x0'_at1_check : chkS' (crt pf_x0'_at1) = EqJ sU (comp 'I one_map) (comp plus0N one_map).
Proof. vm_compute. reflexivity. Qed.
Theorem one_eq_one_plus_0 : agreeS sU (comp 'I one_map) (comp plus0N one_map).
Proof. exact (proj1 (chkS'_agree _ _ _ _ cert_x0'_at1_check)). Qed.

(** ** not (not b) = b *)
Lemma notnot_check' : chkS' (crt pf_notnot) = EqJ sB (comp notB notB) 'I.
Proof. vm_compute. reflexivity. Qed.
Theorem not_not : agreeS sB (comp notB notB) 'I.
Proof. exact (proj1 (chkS'_agree _ _ _ _ notnot_check')). Qed.

(** ** Refusals *)
Theorem no_cert_plus0_succ : forall c, chkS' c <> EqJ sN plus0N m19.sucp.
Proof.
  intros c H. apply chkS'_agree in H as [H _].
  pose proof (agreeS_trans _ _ _ _ x_eq_x_plus_0 H) as K. apply agreeS_N_agree in K.
  assert (Hz : 'I @ zero ==> zero) by (apply I_iff; reflexivity).
  pose proof (proj1 (K 0 zero) Hz) as Hs. cbn [numeral] in Hs.
  pose proof (eval_deterministic _ _ Hs _ (m19.sucp_eval zero)) as E. unfold succ, zero in E. discriminate.
Qed.
Lemma trans_mismatch_refused : chkS' (rl 2 [sN; 'I; plus0N; plus0N] cert_x0' cert_x0') = Lf.
Proof. vm_compute. reflexivity. Qed.
Lemma instance_refused' : chkS' (rl 5 [sU; 'K1 tt; sN; 'I; plus0N] cert_x0' (crt (t_const 28 sU tt sB))) = Lf.
Proof. vm_compute. reflexivity. Qed.
(** an invalid sort code is refused even by refl *)
Lemma invalid_sort_refused : chkS' (crt (p_refl (Sm (Sm (Sm (Sm Lf)))) 'I)) = Lf.
Proof. vm_compute. reflexivity. Qed.

Eval vm_compute in [(nrules cert_x0', nsize cert_x0'); (nrules (crt pf_x0'_at1), nsize (crt pf_x0'_at1))].

Definition r102_results := (x_eq_x_plus_0, one_eq_one_plus_0, not_not, no_cert_plus0_succ,
  trans_mismatch_refused, instance_refused', invalid_sort_refused).
Print Assumptions r102_results.
