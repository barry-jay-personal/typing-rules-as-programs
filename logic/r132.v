(** * r132 (2026-12-06): commutativity of addition from two lemmas (the HOL answer to
    Boyer–Moore).  m + n = n + m is proved by induction on m with parameter n; the
    base cites Lemma A (x = x + 0, r102's certificate) and the step cites Lemma B
    (m + succ n = succ (m + n)).  Each lemma enters cert_comm through an instance
    rule (rule 5): Lemma B as its first premise, Lemma A as the premise of a symmetry
    (rule 1) that is the instance's first premise.  So the lemma certificates are
    subtrees of cert_comm, and no soundness proof is redone: chkS4 checks the whole.  semantic_equal, which has
    no lemmas, refuses the same equation (r127, plus_comm_refused). *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r102 r109 r119 r125.
Open Scope string_scope.
From Stdlib Require Import NArith.

Definition swap : Combination := pr 'snd 'fst.                         (* (x, y) |-> (y, x) *)
Definition plusC : Combination := comp plusP swap.                      (* (m, n) |-> n + m *)

(** ** Lemma A: x = x + 0 at N (r102) *)
Definition pf_lemA : pf := pf_x0'.
Definition cert_lemA : Combination := crt pf_lemA.

(** ** Lemma B: m + succ n = succ (m + n) at N * N, by induction on m with parameter n *)
Definition plusSR : Combination := comp plusP (pr 'fst (comp m19.sucp 'snd)).   (* (m, n) |-> m + succ n *)
Definition sucPlus : Combination := comp m19.sucp plusP.                         (* (m, n) |-> succ (m + n) *)
(* the induction is run on  succ o plusP o (fst, snd), the form the normaliser reaches;
   eta for pairs and law0 bring it back to sucPlus *)
Definition sucPlus' : Combination := comp m19.sucp (comp plusP (pr 'fst 'snd)).
Definition pf_eta (s : Combination) : pf :=                                      (* (fst, snd) = I *)
  ptr (p_prc (p_sym (p_law0 s 'fst)) (p_sym (p_law0 s 'snd))) (p_etapr (t_I s)).
Definition pf_sucPlus' : pf :=                                                   (* sucPlus' = sucPlus *)
  p_congSR ('K1 m19.sucp) (ptr (p_congSR ('K1 plusP) (pf_eta (Fk sN sN))) (p_law0 (Fk sN sN) plusP)).
Definition pf_lemB : pf :=
  ptr (by_indN 60 sN plusSR hS) (ptr (p_sym (by_indN 60 sN sucPlus' hS)) pf_sucPlus').
Definition cert_lemB : Combination := crt pf_lemB.

(** ** Commutativity: plusC = recN 'I hS = plusP, by induction on m with parameter n *)
(* base: plusC o at0 zero = I at N, through Lemma A instanced at I *)
Definition pf_comm_base : pf := p_via 60 sN (p_sym pf_lemA) 'I (comp plusC (at0 zero)) 'I.
(* step: plusC o stepNm = hS o withI plusC at N * N, through Lemma B instanced at swap *)
Definition pf_comm_step : pf := p_via 60 (Fk sN sN) pf_lemB swap (comp plusC stepNm) (comp hS (withI plusC)).
Definition pf_comm : pf := p_sym (p_indN pf_comm_base pf_comm_step).
Definition cert_comm : Combination := crt pf_comm.

(** ** The checks *)
Lemma lemA_check : chkS4 cert_lemA = EqJ sN 'I plus0N.
Proof. vm_compute. reflexivity. Qed.
Lemma lemB_check : chkS4 cert_lemB = EqJ (Fk sN sN) plusSR sucPlus.
Proof. vm_compute. reflexivity. Qed.
Lemma plus_comm_check : chkS4 cert_comm = EqJ (Fk sN sN) plusP (comp plusP (pr 'snd 'fst)).
Proof. vm_compute. reflexivity. Qed.

(** the lemma certificates are subtrees of cert_comm *)
Fixpoint occurs (c t : Combination) : bool :=
  ceq c t || match t with Lf => false | Sm a => occurs c a | Fk a b => occurs c a || occurs c b end.
Lemma lemmas_in_comm : occurs cert_lemA cert_comm = true /\ occurs cert_lemB cert_comm = true.
Proof. split; vm_compute; reflexivity. Qed.

(** ** The theorems *)
Theorem plus_comm_holds : agreeS (Fk sN sN) plusP (comp plusP (pr 'snd 'fst)).
Proof. exact (proj1 (chkS4_agree _ _ _ _ plus_comm_check)). Qed.

Definition thm_comm : Combination := 'tagged[sg cert_comm, Fk thm_nm Lf].
Theorem plus_comm_is_a_Thm : infer O_Thm @ thm_comm ==> Sm Thm /\
  chkS4 cert_comm = EqJ (Fk sN sN) plusP (comp plusP (pr 'snd 'fst)).
Proof.
  destruct O_Thm_declares as [HT HS]. split; [|exact plus_comm_check].
  apply (Thm_intro_O O_Thm HT HS). rewrite plus_comm_check. reflexivity.
Qed.

Eval vm_compute in [(nrules cert_lemA, nsize cert_lemA); (nrules cert_lemB, nsize cert_lemB); (nrules cert_comm, nsize cert_comm)].

Print Assumptions plus_comm_holds.
Print Assumptions plus_comm_is_a_Thm.
