(** * The recursion form for numerals (2026-12-01).
    natrec u f n = n (u * \m. f m (natrec u f m)), on Scott numerals.
    Rule: if u : T|zero| and f : Pi Nat (m |-> T|m| -> T|succ m|), and T
    respects evaluation, then natrec u f : Pi Nat T. *)
From Stdlib Require Import String List Bool Arith Lia.
From BigStep Require Import tree typing soundness paper_ontology booleans functions identifiers department.
From Meta Require Import m13 m14 m15 m16 m17 m18.
From Meta Require m1 m2.
Local Notation PO := paper_ontology.
Local Ltac fwd := split2; evaluate2; repeat first [eassumption | progress evaluate2].
Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.

(** The successor as a program. *)
Definition sucp : Combination := Eval vm_compute in to_tree (star "x"
  (Val Lf @@ (Val Lf @@ (Val (Sm Lf) @@ (Val (Sm (Sm 'snd)) @@ (Val (Sm Lf) @@ Ref "x")))) @@ Val ('label[nat_nm]))).
Lemma sucp_eval : forall m, sucp @ m ==> succ m.
Proof. intros m; unfold sucp, succ, Nat. fwd. Qed.

Definition natrec_body : Combination := Eval vm_compute in to_tree
  (star "self" (star "u" (star "f" (star "n"
    (Ref "n" @@ (Ref "u" ''* star "m" (Ref "f" @@ Ref "m" @@ (Ref "self" @@ Ref "u" @@ Ref "f" @@ Ref "m")))))))).
Definition natrec : Combination := Z natrec_body.
Local Opaque natrec.

Lemma natrec_unfold : forall u f n w, natrec @ u @r f @r n ==> w ->
  natrec_body @ natrec @r u @r f @r n ==> w.
Proof.
  intros u f n w H.
  destruct (appl_inv _ _ _ _ H) as [p [Hp Hw]]. destruct (app2_inv _ _ _ _ Hp) as [q [Hq Hp']].
  Local Transparent natrec. unfold natrec in Hq. Local Opaque natrec.
  apply Z_unfold_inv in Hq. change (Z natrec_body) with natrec in Hq.
  eapply eval_appl; [eapply eval_appl; [exact Hq|exact Hp']|exact Hw].
Qed.

Lemma natrec_zero_inv : forall u f w, natrec @ u @r f @r zero ==> w -> w = u.
Proof. intros u f w H. apply natrec_unfold in H. unfold natrec_body, zero in H. crunch; crunch; detx; reflexivity. Qed.

Lemma natrec_succ_inv : forall u f m w, natrec @ u @r f @r succ m ==> w ->
  exists acc p, natrec @ u @r f @r m ==> acc /\ f @ m ==> p /\ p @ acc ==> w.
Proof.
  intros u f m w H. apply natrec_unfold in H. unfold natrec_body, succ in H. crunch; crunch; crunch; detx.
  do 2 eexists; split; [eapply eval_appl; [eapply app2; eassumption|eassumption]|split; eassumption].
Qed.

Lemma PO_nat : PO @ nat_nm @r tp PO ==> Sm D_nat.
Proof. apply PO_static; vm_compute; reflexivity. Qed.
Lemma numeral_typed : forall k, infer PO @ numeral k ==> Sm Nat.
Proof.
  induction k as [|k IH]; [exact m2.zero_Nat|].
  cbn [numeral]. unfold succ, Nat. apply (infer_tag PO _ _ ('S2['snd, 'K1 Nat]) D_nat); [ |exact PO_nat|].
  - apply (infer_fork PO (Sm 'snd) ('K1 (numeral k)) (Sm 'snd) ('K1 Nat)); [reflexivity| |apply infer_fork; [reflexivity|apply infer_leaf|exact IH|reflexivity]|reflexivity].
    apply infer_stem, (concrete_is_self_typed PO); reflexivity.
  - unfold D_nat. eapply app2; [apply guard_of_pair|apply nat_guard_hit; right; reflexivity].
Qed.

(** The rule, and its soundness. *)
Theorem natrec_sound : forall u f nf T,
  respects T -> has u (T (Sm zero)) ->
  has f (TPi (base Nat) (fun m => TPi (T m) (fun _ => T (Fk (Sm sucp) m)))) ->
  natrec @ u @r f ==> nf -> has nf (TPi (base Nat) T).
Proof.
  intros u f nf T HT Hu Hf Hnf.
  assert (Main : forall k w, natrec @ u @r f @r numeral k ==> w -> has w (T (Sm (numeral k)))).
  { induction k as [|k IH]; intros w Hw.
    - cbn [numeral] in *. pose proof (natrec_zero_inv _ _ _ Hw) as ->. exact Hu.
    - cbn [numeral] in Hw. destruct (natrec_succ_inv _ _ _ _ Hw) as [acc [p [Hacc [Hp Hpw]]]].
      pose proof (IH acc Hacc) as Hacc'.
      pose proof (Hf (numeral k) (proj2 (has_base _ _) (numeral_typed k)) p Hp acc Hacc' w Hpw) as Hw'.
      apply (proj1 (HT _ _ (eval_pair _ _ _ _ _ (eval_val _) (eval_val _) (sucp_eval (numeral k))) w)) in Hw'.
      exact Hw'. }
  intros a Ha w Hw. apply has_base in Ha. destruct (m2.nat_values _ Ha) as [k ->].
  apply Main. eapply eval_appl; [exact Hnf|exact Hw].
Qed.

(** As a form: natrec u f, built from forms u and f, is a form. *)
Inductive DFr : Combination -> Ty -> Prop :=
| DFr_df : forall v T, DF v T -> DFr v T
| DFr_natrec : forall u f nf T, respects T -> DFr u (T (Sm zero)) ->
    DFr f (TPi (base Nat) (fun m => TPi (T m) (fun _ => T (Fk (Sm sucp) m)))) ->
    natrec @ u @r f ==> nf -> DFr nf (TPi (base Nat) T).
Theorem DFr_sound : forall v T, DFr v T -> has v T.
Proof.
  intros v T H; induction H as [v T H|u f nf T HT Hu IHu Hf IHf Hnf].
  - apply DF_sound, H.
  - exact (natrec_sound u f nf T HT IHu IHf Hnf).
Qed.
Print Assumptions DFr_sound.

(** src_type42 port (reflect_flat): nr_tt, nr_tt_eval and nr_tt_by_forms cut (Barry, 2026-12-05). *)
