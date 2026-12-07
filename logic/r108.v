(** * r108 (2026-12-04): propositions and theorems on programs (design stage).
    A proposition at sort s is a program p : s -> B.  It holds when
    agreeS s p (K1 tt); a theorem of it is a certificate of the judgement
      ThmJ s p := EqJ s p (K1 tt)
    checked by r101's chkS'.  No new checker, no chkBP.
    - Connectives as programs on B * B by boolean case: andB, orB, impB, eqB
      (and r100's notB : B -> B).
    - andI and mp are derived rules: Rocq functions building certificates
      from r101's rules; andI_cert_ok, mp_cert_ok.  mp needs one side
      condition, a certificate of TotJ s q B (the consequent is a proposition).
    - The law that would remove that side condition (bcase unfolded at
      pr (K1 tt) M, no totality) is proved sound semantically, not added.
    - Examples by vm_compute: modus ponens at B (b && tt == b, and the
      implication, give not (not b) == b), andI, refusals, and a proposition
      at N about a program at B. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness booleans department.
From BigStep Require lists identifiers functions.
From Meta Require m19.
From Reflect Require Import r1 r92 r97 r98 r99 r100 r101 r102.
Open Scope string_scope.
From Stdlib Require Import NArith.

(** ** Propositions and theorems *)
Definition T : Combination := 'K1 tt.
Definition ThmJ (s p : Combination) : Combination := EqJ s p T.     (* p holds at s *)
Definition PropJ (s p : Combination) : Combination := TotJ s p sB.  (* p is a proposition at s *)

(** A theorem's program is a proposition: agreement with K1 tt makes p total
    into B.  So a theorem needs no separate well-formedness evidence. *)
Theorem thm_is_prop : forall s p, holdsJ (ThmJ s p) -> holdsJ (PropJ s p).
Proof.
  intros s p H a Ha. exists tt. split; [|apply vals_tt].
  apply (H a Ha). apply K_iff. reflexivity.
Qed.
Theorem Thm_sound : forall c s p, chkS' c = ThmJ s p ->
  validS s = true /\ forall a, vals s a -> p @ a ==> tt.
Proof.
  intros c s p H. apply chkS'_agree in H as [H V]. split; [exact V|].
  intros a Ha. apply (H a Ha). apply K_iff. reflexivity.
Qed.

(** ** Connectives (argument x '* y, case on x) *)
Definition andB : Combination := bcase 'I ('K1 ff).     (* B * B -> B *)
Definition orB : Combination := bcase ('K1 tt) 'I.
Definition impB : Combination := bcase 'I ('K1 tt).
Definition eqB : Combination := bcase 'I notB.
Definition andP (p q : Combination) := comp andB (pr p q).
Definition orP (p q : Combination) := comp orB (pr p q).
Definition impP (p q : Combination) := comp impB (pr p q).
Definition eqP (p q : Combination) := comp eqB (pr p q).

(** ** One rule node, checked symbolically *)
Lemma premOK_self : forall p, premOK p p = true.
Proof. intros [| |a b]; cbn [premOK]; [reflexivity|apply ceq_iff; reflexivity|apply ceq_iff; reflexivity]. Qed.
Lemma premOK_Lf : forall r, premOK Lf r = true. Proof. reflexivity. Qed.

Lemma rl_ok : forall n ps c1 c2 p1 p2 J,
  ruleN' n (tup ps) = RJ p1 p2 J -> validJ J = true ->
  premOK p1 (chkS' c1) = true -> premOK p2 (chkS' c2) = true -> chkS' (rl n ps c1 c2) = J.
Proof.
  intros n ps c1 c2 p1 p2 J H V H1 H2. unfold rl. cbn [chkS']. unfold ruleV.
  rewrite table_spec, H. unfold RJ. cbn [functions.right_of]. rewrite V.
  change ((if premOK p1 (chkS' c1) && premOK p2 (chkS' c2) then J else Lf) = J).
  rewrite H1, H2. reflexivity.
Qed.

Lemma valid_of : forall c s f g, chkS' c = EqJ s f g -> validS s = true.
Proof. intros c s f g H. exact (proj2 (chkS'_agree _ _ _ _ H)). Qed.

(** Certificates of single rules, with their checks. *)
Definition c_sym s f g c := rl 1 [s; f; g] c Lf.
Definition c_trans s f g h c1 c2 := rl 2 [s; f; g; h] c1 c2.
Definition c_congSL s f g u c := rl 3 [s; f; g; u] c Lf.
Definition c_congSR s u f g c := rl 4 [s; u; f; g] c Lf.
Definition c_pre s' M s f g c ct := rl 5 [s'; M; s; f; g] c ct.
Definition c_law0 s a := rl 6 [s; a] Lf Lf.
Definition c_law1 s a := rl 7 [s; a] Lf Lf.
Definition c_assoc s f g h := rl 8 [s; f; g; h] Lf Lf.
Definition c_sdist s u v M := rl 9 [s; u; v; M] Lf Lf.
Definition c_kabs s s2 c M ct := rl 10 [s; s2; c; M] ct Lf.
Definition c_bcT p G H := rl 17 [p; G; H] Lf Lf.
Definition c_ttt s0 := rl 28 [s0] Lf Lf.

Section Rules.
Variables (s f g h u M s2 p G H c c1 c2 ct : Combination).
Hypothesis V : validS s = true.

Lemma c_sym_ok : chkS' c = EqJ s f g -> chkS' (c_sym s f g c) = EqJ s g f.
Proof. intro E. eapply rl_ok; [reflexivity|exact (valid_of _ _ _ _ E)|rewrite E; apply premOK_self|reflexivity]. Qed.
Lemma c_trans_ok : chkS' c1 = EqJ s f g -> chkS' c2 = EqJ s g h -> chkS' (c_trans s f g h c1 c2) = EqJ s f h.
Proof. intros E1 E2. eapply rl_ok; [reflexivity|exact (valid_of _ _ _ _ E1)|rewrite E1; apply premOK_self|rewrite E2; apply premOK_self]. Qed.
Lemma c_congSL_ok : chkS' c = EqJ s f g -> chkS' (c_congSL s f g u c) = EqJ s ('S2[f, u]) ('S2[g, u]).
Proof. intro E. eapply rl_ok; [reflexivity|exact (valid_of _ _ _ _ E)|rewrite E; apply premOK_self|reflexivity]. Qed.
Lemma c_congSR_ok : chkS' c = EqJ s f g -> chkS' (c_congSR s u f g c) = EqJ s ('S2[u, f]) ('S2[u, g]).
Proof. intro E. eapply rl_ok; [reflexivity|exact (valid_of _ _ _ _ E)|rewrite E; apply premOK_self|reflexivity]. Qed.
Lemma c_law0_ok : chkS' (c_law0 s f) = EqJ s (comp f 'I) f.
Proof. eapply rl_ok; [reflexivity|exact V|reflexivity|reflexivity]. Qed.
Lemma c_law1_ok : chkS' (c_law1 s f) = EqJ s (comp 'I f) f.
Proof. eapply rl_ok; [reflexivity|exact V|reflexivity|reflexivity]. Qed.
Lemma c_assoc_ok : chkS' (c_assoc s f g h) = EqJ s (comp (comp f g) h) (comp f (comp g h)).
Proof. eapply rl_ok; [reflexivity|exact V|reflexivity|reflexivity]. Qed.
Lemma c_sdist_ok : chkS' (c_sdist s f g M) = EqJ s (comp ('S2[f, g]) M) ('S2[comp f M, comp g M]).
Proof. eapply rl_ok; [reflexivity|exact V|reflexivity|reflexivity]. Qed.
Lemma c_kabs_ok : chkS' ct = TotJ s M s2 -> chkS' (c_kabs s s2 c M ct) = EqJ s (comp ('K1 c) M) ('K1 c).
Proof. intro E. eapply rl_ok; [reflexivity|exact V|rewrite E; apply premOK_self|reflexivity]. Qed.
Lemma c_ttt_ok : chkS' (c_ttt s) = TotJ s T sB.
Proof. eapply rl_ok; [reflexivity|cbn [validJ TotJ]; rewrite V; reflexivity|reflexivity|reflexivity]. Qed.
End Rules.

Lemma c_bcT_ok : forall p G H, validS p = true -> chkS' (c_bcT p G H) = EqJ p (comp (bcase G H) (at0 tt)) G.
Proof. intros p G H V. eapply rl_ok; [reflexivity|exact V|reflexivity|reflexivity]. Qed.
Lemma c_pre_ok : forall s' M s f g c ct, validS s' = true ->
  chkS' c = EqJ s f g -> chkS' ct = TotJ s' M s -> chkS' (c_pre s' M s f g c ct) = EqJ s' (comp f M) (comp g M).
Proof. intros s' M s f g c ct V E1 E2. eapply rl_ok; [reflexivity|exact V|rewrite E1; apply premOK_self|rewrite E2; apply premOK_self]. Qed.

(** ** Derived rules *)
(** comp (at0 tt) M = pr T M at s, given M total at s (into any valid s2). *)
Definition KP : Combination := 'K1 'pair.
Definition c_at0 s s2 M ct : Combination :=
  let a2 := c_sdist s KP T M in
  let a5 := c_congSL s (comp KP M) KP (comp T M) (c_kabs s s2 'pair M ct) in
  let a6 := c_congSR s KP (comp T M) T (c_kabs s s2 tt M ct) in
  let a7 := c_trans s (comp ('S2[KP, T]) M) ('S2[comp KP M, comp T M]) ('S2[KP, T]) a2
              (c_trans s ('S2[comp KP M, comp T M]) ('S2[KP, comp T M]) ('S2[KP, T]) a5 a6) in
  let a8 := c_congSL s (comp ('S2[KP, T]) M) ('S2[KP, T]) (comp 'I M) a7 in
  let a10 := c_congSR s ('S2[KP, T]) (comp 'I M) M (c_law1 s M) in
  c_trans s (comp (at0 tt) M) ('S2[comp ('S2[KP, T]) M, comp 'I M]) (pr T M) (c_sdist s ('S2[KP, T]) 'I M)
    (c_trans s ('S2[comp ('S2[KP, T]) M, comp 'I M]) ('S2['S2[KP, T], comp 'I M]) (pr T M) a8 a10).

Lemma c_at0_ok : forall s s2 M ct, validS s = true -> chkS' ct = TotJ s M s2 ->
  chkS' (c_at0 s s2 M ct) = EqJ s (comp (at0 tt) M) (pr T M).
Proof.
  intros s s2 M ct V E. unfold c_at0.
  eapply c_trans_ok; [apply c_sdist_ok, V|].
  eapply c_trans_ok; [|apply c_congSR_ok, c_law1_ok, V].
  apply c_congSL_ok.
  eapply c_trans_ok; [apply c_sdist_ok, V|].
  eapply c_trans_ok; [apply c_congSL_ok, (c_kabs_ok _ _ _ _ _ V E)|apply c_congSR_ok, (c_kabs_ok _ _ _ _ _ V E)].
Qed.

(** bcase G H unfolded at pr T M: comp (bcase G H) (pr T M) = comp G M at s,
    given ct : TotJ s M p (p the parameter sort of the case). *)
Definition c_unf s p G H M ct : Combination :=
  let X := bcase G H in
  let b1 := c_congSR s ('K1 X) (comp (at0 tt) M) (pr T M) (c_at0 s p M ct) in
  let b2 := c_assoc s X (at0 tt) M in
  let b4 := c_pre s M p (comp X (at0 tt)) G (c_bcT p G H) ct in
  c_trans s (comp X (pr T M)) (comp X (comp (at0 tt) M)) (comp G M)
    (c_sym s (comp X (comp (at0 tt) M)) (comp X (pr T M)) b1)
    (c_trans s (comp X (comp (at0 tt) M)) (comp (comp X (at0 tt)) M) (comp G M)
       (c_sym s (comp (comp X (at0 tt)) M) (comp X (comp (at0 tt) M)) b2) b4).

Lemma c_unf_ok : forall s p G H M ct, validS s = true -> validS p = true -> chkS' ct = TotJ s M p ->
  chkS' (c_unf s p G H M ct) = EqJ s (comp (bcase G H) (pr T M)) (comp G M).
Proof.
  intros s p G H M ct V Vp E. unfold c_unf.
  eapply c_trans_ok; [apply c_sym_ok, c_congSR_ok, c_at0_ok; assumption|].
  eapply c_trans_ok; [apply c_sym_ok, c_assoc_ok, V|].
  apply c_pre_ok; [exact V|apply c_bcT_ok, Vp|exact E].
Qed.

(** pr p q = pr T q from p = T *)
Definition c_prL s p q c1 : Combination :=
  c_congSL s ('S2[KP, p]) ('S2[KP, T]) q (c_congSR s KP p T c1).
Lemma c_prL_ok : forall s p q c1, chkS' c1 = ThmJ s p -> chkS' (c_prL s p q c1) = EqJ s (pr p q) (pr T q).
Proof. intros s p q c1 E. apply c_congSL_ok, c_congSR_ok, E. Qed.

(** Modus ponens: from p = T and impB o pr p q = T, and q total into B, q = T. *)
Definition mp_cert s p q c1 c2 ct : Combination :=
  let m3 := c_congSR s ('K1 impB) (pr p q) (pr T q) (c_prL s p q c1) in
  let m4 := c_trans s (impP T q) (impP p q) T (c_sym s (impP p q) (impP T q) m3) c2 in
  let m6 := c_trans s (impP T q) (comp 'I q) q (c_unf s sB 'I T q ct) (c_law1 s q) in
  c_trans s q (impP T q) T (c_sym s (impP T q) q m6) m4.

Theorem mp_cert_ok : forall s p q c1 c2 ct,
  chkS' c1 = ThmJ s p -> chkS' c2 = ThmJ s (impP p q) -> chkS' ct = PropJ s q ->
  chkS' (mp_cert s p q c1 c2 ct) = ThmJ s q.
Proof.
  intros s p q c1 c2 ct E1 E2 E3. pose proof (valid_of _ _ _ _ E1) as V. unfold mp_cert.
  eapply c_trans_ok; [apply c_sym_ok|].
  - eapply c_trans_ok; [apply c_unf_ok; [exact V|reflexivity|exact E3]|apply c_law1_ok, V].
  - eapply c_trans_ok; [apply c_sym_ok, c_congSR_ok, c_prL_ok, E1|exact E2].
Qed.

(** Conjunction introduction: from p = T and q = T, andB o pr p q = T.  No side condition. *)
Definition andI_cert s p q c1 c2 : Combination :=
  let m2 := c_trans s (pr p q) (pr T q) (pr T T) (c_prL s p q c1) (c_congSR s ('S2[KP, T]) q T c2) in
  let m3 := c_congSR s ('K1 andB) (pr p q) (pr T T) m2 in
  let m5 := c_trans s (andP T T) (comp 'I T) T (c_unf s sB 'I ('K1 ff) T (c_ttt s)) (c_law1 s T) in
  c_trans s (andP p q) (andP T T) T m3 m5.

Theorem andI_cert_ok : forall s p q c1 c2,
  chkS' c1 = ThmJ s p -> chkS' c2 = ThmJ s q -> chkS' (andI_cert s p q c1 c2) = ThmJ s (andP p q).
Proof.
  intros s p q c1 c2 E1 E2. pose proof (valid_of _ _ _ _ E1) as V. unfold andI_cert.
  eapply c_trans_ok.
  - apply c_congSR_ok. eapply c_trans_ok; [apply c_prL_ok, E1|apply c_congSR_ok, E2].
  - eapply c_trans_ok; [apply c_unf_ok; [exact V|reflexivity|apply c_ttt_ok, V]|apply c_law1_ok, V].
Qed.

(** Semantic corollaries *)
Corollary mp_sound : forall s p q c1 c2 ct,
  chkS' c1 = ThmJ s p -> chkS' c2 = ThmJ s (impP p q) -> chkS' ct = PropJ s q ->
  agreeS s q T.
Proof. intros. exact (proj1 (chkS'_agree _ _ _ _ (mp_cert_ok _ _ _ _ _ _ H H0 H1))). Qed.

(** ** The law that would make mp's side condition unnecessary (not added to the checker).
    bcase G H o pr (K1 tt) M = G o M at any s: both sides diverge where M does. *)
Theorem bcT_pr_sound : forall s G H M, agreeS s (comp (bcase G H) (pr T M)) (comp G M).
Proof.
  intros s G H M a _ w. rewrite !comp_iff. split.
  - intros (v & Hv & Hw). apply pr_iff in Hv as (x & y & Hx & Hy & ->). apply K_iff in Hx. subst x.
    exists y. split; [exact Hy|]. apply form3_iff, BC_tt in Hw. exact Hw.
  - intros (y & Hy & Hw). exists (tt '* y). split; [apply pr_iff; exists tt, y; repeat split; [apply K_iff|]; auto|].
    apply form3_iff, BC_tt. exact Hw.
Qed.

(** ** Examples at B *)
(** b && tt == b,  (b && tt == b) => (not (not b) == b),  hence  not (not b) == b *)
Definition P1 : Combination := eqP (andP 'I T) 'I.
Definition Q1 : Combination := eqP (comp notB notB) 'I.
Definition P2 : Combination := impP P1 Q1.

(** by boolean case at B * U, then through b |-> (b, ()) *)
Definition by_case_B (e : Combination) : pf :=
  p_via 60 sB (ptr (by_bcase 60 sU (comp e 'fst)) (p_sym (by_bcase 60 sU (comp T 'fst)))) (pr 'I ('K1 Lf)) e T.
Definition cP1 : Combination := crt (by_case_B P1).
Definition cP2 : Combination := crt (by_case_B P2).
Definition tQ1 : Combination := match tinf fuelT sB Q1 with Some t => crt t | None => Lf end.

Lemma cP1_check : chkS' cP1 = ThmJ sB P1. Proof. vm_compute. reflexivity. Qed.
Lemma cP2_check : chkS' cP2 = ThmJ sB P2. Proof. vm_compute. reflexivity. Qed.
Lemma tQ1_check : chkS' tQ1 = PropJ sB Q1. Proof. vm_compute. reflexivity. Qed.

Definition cQ1 : Combination := mp_cert sB P1 Q1 cP1 cP2 tQ1.
Theorem mp_example : chkS' cQ1 = ThmJ sB Q1.
Proof. exact (mp_cert_ok _ _ _ _ _ _ cP1_check cP2_check tQ1_check). Qed.
Lemma mp_example_vm : chkS' cQ1 = ThmJ sB Q1. Proof. vm_compute. reflexivity. Qed.
Corollary not_not_eqB : agreeS sB Q1 T.
Proof. exact (proj1 (chkS'_agree _ _ _ _ mp_example)). Qed.

(** andI at matching sorts *)
Definition cAnd : Combination := andI_cert sB P1 Q1 cP1 cQ1.
Theorem andI_example : chkS' cAnd = ThmJ sB (andP P1 Q1).
Proof. exact (andI_cert_ok _ _ _ _ _ cP1_check mp_example). Qed.
Lemma andI_example_vm : chkS' cAnd = ThmJ sB (andP P1 Q1). Proof. vm_compute. reflexivity. Qed.

(** ** Refusals *)
(** The counterpart of not_b_has_no_Thm2: no certificate proves the proposition I (b itself) at B. *)
Theorem no_thm_I : forall c, chkS' c <> ThmJ sB 'I.
Proof.
  intros c E. apply Thm_sound in E as [_ K].
  pose proof (K ff vals_ff) as Hf. apply I_iff in Hf.
  assert (D : ceq tt ff = false) by (vm_compute; reflexivity). rewrite Hf in D.
  rewrite (proj2 (ceq_iff ff ff) eq_refl) in D. discriminate.
Qed.
(** andI at different sorts: P1 at B, the proposition T at N. *)
Definition cTN : Combination := crt (p_refl sN T).
Lemma cTN_check : chkS' cTN = ThmJ sN T. Proof. vm_compute. reflexivity. Qed.
Lemma andI_sorts_refused : chkS' (andI_cert sB P1 T cP1 cTN) = Lf.
Proof. vm_compute. reflexivity. Qed.
Lemma andI_sorts_refused' : chkS' (andI_cert sN P1 T cP1 cTN) = Lf.
Proof. vm_compute. reflexivity. Qed.
(** mp without its side condition (ct = Lf) is refused. *)
Lemma mp_no_tot_refused : chkS' (mp_cert sB P1 Q1 cP1 cP2 Lf) = Lf.
Proof. vm_compute. reflexivity. Qed.

(** ** A proposition at N about a program into B:  isZ (x + 0) == isZ x *)
Definition isZ : Combination := comp (recN T ('K1 ff)) (pr 'I ('K1 Lf)).     (* N -> B *)
Definition PN : Combination := eqP (comp isZ plus0N) isZ.
(** b == b at B, by case *)
Definition c_eqrefl : pf := by_case_B (eqP 'I 'I).
Lemma c_eqrefl_check : chkS' (crt c_eqrefl) = ThmJ sB (eqP 'I 'I). Proof. vm_compute. reflexivity. Qed.
(** isZ o plus0N = isZ, from x = x + 0 (r102) by congruence *)
Definition c_isZ : Combination :=
  c_trans sN (comp isZ plus0N) (comp isZ 'I) isZ
    (c_congSR sN ('K1 isZ) plus0N 'I (c_sym sN 'I plus0N cert_x0')) (c_law0 sN isZ).
Definition c_PN_1 : Combination :=     (* PN = eqP isZ isZ *)
  c_congSR sN ('K1 eqB) (pr (comp isZ plus0N) isZ) (pr isZ isZ)
    (c_congSL sN ('S2[KP, comp isZ plus0N]) ('S2[KP, isZ]) isZ (c_congSR sN KP (comp isZ plus0N) isZ c_isZ)).
Definition pf_PN_2 : pf := p_via 60 sN c_eqrefl isZ (eqP isZ isZ) T.   (* eqP isZ isZ = T *)
Definition cPN : Combination := c_trans sN PN (eqP isZ isZ) T c_PN_1 (crt pf_PN_2).
Lemma cPN_check : chkS' cPN = ThmJ sN PN. Proof. vm_compute. reflexivity. Qed.

(** ** Sizes: (rule nodes, tree nodes) *)
Eval vm_compute in [(nrules cP1, nsize cP1); (nrules cP2, nsize cP2); (nrules tQ1, nsize tQ1);
  (nrules cQ1, nsize cQ1); (nrules cAnd, nsize cAnd); (nrules cPN, nsize cPN)].
(* the derived rules' own overhead: with Lf for the premises *)
Eval vm_compute in [(nrules (mp_cert sB P1 Q1 Lf Lf Lf), nsize (mp_cert sB P1 Q1 Lf Lf Lf));
  (nrules (andI_cert sB P1 Q1 Lf Lf), nsize (andI_cert sB P1 Q1 Lf Lf))].
Eval vm_compute in (nsize P1, nsize Q1, nsize impB, nsize isZ, nsize PN).

Definition r108_results := (thm_is_prop, Thm_sound, mp_cert_ok, andI_cert_ok, mp_sound, bcT_pr_sound,
  mp_example, mp_example_vm, not_not_eqB, andI_example, andI_example_vm, no_thm_I, andI_sorts_refused,
  andI_sorts_refused', mp_no_tot_refused, cPN_check).
Print Assumptions r108_results.
