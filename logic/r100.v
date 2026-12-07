(** * r100 (2026-12-04): the examples, checked by chkS (vm_compute) and
    concluded as agreeS theorems through r98's chkS_sound.
    - x = x + 0 on r92's plus0T (r92's induction rule indT);
    - the instance of x = x + 0 at 1;
    - not (not b) = b by boolean case;
    - refusals. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness booleans department.
From BigStep Require lists identifiers functions.
From Meta Require m19.
From Reflect Require Import r1 r92 r97 r98 r99.
Open Scope string_scope.
From Stdlib Require Import NArith.

(** ** x = x + 0 *)
Definition pf_x0 : pf :=
  p_indT (p_trans (p_law1 sN m19.sucp) (p_sym (p_law0 sN m19.sucp))) (p_run 20 'I zero).
Definition cert_x0 : Combination := crt pf_x0.
Lemma cert_x0_check : chkS 20 cert_x0 = EqJ sN 'I plus0T.
Proof. vm_compute. reflexivity. Qed.
Theorem x_eq_x_plus_0_S : agreeS sN 'I plus0T.
Proof. exact (chkS_agree _ _ _ _ _ cert_x0_check). Qed.

(** ** The instance at 1: pre-composition with the map  () |-> 1  at sort U *)
Definition one_map : Combination := comp m19.sucp ('K1 zero).
Definition pf_x0_at1 : pf :=
  match tinf fuelT sU one_map with Some t => p_pre pf_x0 t | None => p_refl sU Lf end.
Lemma cert_x0_at1_check : chkS 20 (crt pf_x0_at1) = EqJ sU (comp 'I one_map) (comp plus0T one_map).
Proof. vm_compute. reflexivity. Qed.
Theorem one_eq_one_plus_0_S : agreeS sU (comp 'I one_map) (comp plus0T one_map).
Proof. exact (chkS_agree _ _ _ _ _ cert_x0_at1_check). Qed.

(** ** not (not b) = b, by boolean case *)
Definition notU : Combination := bcase ('K1 ff) ('K1 tt).          (* B * U -> B *)
Definition notB : Combination := comp notU (pr 'I ('K1 Lf)).       (* B -> B *)
Definition sBU : Combination := Fk sB sU.
Definition pf_notnot_U : pf :=
  ptr (by_bcase 60 sU (comp (comp notB notB) 'fst)) (p_sym (by_bcase 60 sU 'fst)).
Definition pf_notnot : pf := p_via 60 sB pf_notnot_U (pr 'I ('K1 Lf)) (comp notB notB) 'I.
Lemma notnot_check : chkS 10 (crt pf_notnot) = EqJ sB (comp notB notB) 'I.
Proof. vm_compute. reflexivity. Qed.
Theorem not_not_S : agreeS sB (comp notB notB) 'I.
Proof. exact (chkS_agree _ _ _ _ _ notnot_check). Qed.

(** ** Refusals *)
(** No certificate proves x + 0 = succ x. *)
Theorem no_cert_plus0_succ_S : forall d c, chkS d c <> EqJ sN plus0T m19.sucp.
Proof.
  intros d c H. apply chkS_agree, agreeS_N_agree in H.
  pose proof (proj1 (H 0 zero) plus0T_zero) as Hs. cbn [numeral] in Hs.
  pose proof (eval_deterministic _ _ Hs _ (m19.sucp_eval zero)) as E. unfold succ, zero in E. discriminate.
Qed.
(** trans misapplied: x = x + 0 twice does not chain (the middle programs differ). *)
Lemma trans_misapplied_refused : chkS 20 (rl 2 [sN; 'I; plus0T; plus0T] cert_x0 cert_x0) = Lf.
Proof. vm_compute. reflexivity. Qed.
(** an instance through a map whose values are not numerals: () |-> tt, at N, is refused. *)
Lemma instance_refused : chkS 20 (rl 5 [sU; 'K1 tt; sN; 'I; plus0T] cert_x0 (crt (t_const 28 sU tt sB))) = Lf.
Proof. vm_compute. reflexivity. Qed.

(** ** Sizes: (rule and run nodes, tree nodes) of each certificate *)
Eval vm_compute in [(nrules cert_x0, nsize cert_x0); (nrules (crt pf_x0_at1), nsize (crt pf_x0_at1));
  (nrules (crt pf_notnot), nsize (crt pf_notnot))].

Definition r100_results := (x_eq_x_plus_0_S, one_eq_one_plus_0_S, not_not_S,
  no_cert_plus0_succ_S, trans_misapplied_refused, instance_refused).
Print Assumptions r100_results.
