(** * r109 (2026-12-04): proof_ontology4, stage A: the checker with rule 19.
    - Rule 19 (a free number since r101) becomes bcT_pr:
        agreeS s (bcase G H o pr T M) (G o M),  parameters [s; G; H; M], no premise.
      Its soundness is r108's bcT_pr_sound.  Every other rule is unchanged.
    - The checker reads holes: a certificate Fk Lf i proves the i-th judgement of
      a list H.  chkH H c is the checker with hole judgements H; the checker
      proper is chkS4 c = chkH Lf c (a hole proves nothing).  Holes are what
      generator templates (r111) are made of: the eliminator runs this same
      checker on the template, with the argument judgements as H.
    - chkR4 (relation), chkS4 (function), soundness, and conservativity over
      r101: chkS' c <> Lf -> chkS4 c = chkS' c.  The r102 and r108 certificates
      are re-checked by vm_compute.
    - mp is a two-premise derived rule: mp_cert4 needs no totality premise. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness booleans department.
From BigStep Require lists identifiers functions.
From Meta Require m19.
From Reflect Require Import r1 r92 r97 r98 r99 r100 r101 r102 r103 r108.
Open Scope string_scope.
From Stdlib Require Import NArith.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.

(** ** The table *)
Definition tBCpr : Combination :=
  tRJ tNP tNP (tEq x1 (tcomp (tf3 BC x2 x3) (tpr (tK (tC tt)) x4)) (tcomp x2 x4)).
Definition table4 : list Combination :=
  Eval cbv [table firstn skipn app] in firstn 19 table ++ tBCpr :: skipn 20 table.
Definition tableT4 : Combination := tupL table4.

Definition ruleN4 (n : nat) (P : Combination) : Combination :=
  if Nat.eqb n 19 then
    RJ Lf Lf (EqJ (Lo P) (comp (bcase (Lo (Ro P)) (Lo (Ro (Ro P)))) (pr T (Lo (Ro (Ro (Ro P))))))
                         (comp (Lo (Ro P)) (Lo (Ro (Ro (Ro P))))))
  else ruleN' n P.

Theorem table_spec4 : forall n P, instT (nthP (tg n) tableT4) P = ruleN4 n P.
Proof.
  intros n P. destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]; try reflexivity.
  unfold tableT4, table4, tupL. rewrite !nthP_tg_S. cbn [Ro]. rewrite nthP_Lf. reflexivity.
Qed.

Lemma ruleN4_sound : forall n P p1 p2 J, ruleN4 n P = RJ p1 p2 J -> holdsJ p1 -> holdsJ p2 -> holdsJ J.
Proof.
  intros n P p1 p2 J H H1 H2. unfold ruleN4 in H. destruct (Nat.eqb n 19) eqn:E.
  - injection H as <- <- <-. cbn [holdsJ EqJ]. apply bcT_pr_sound.
  - unfold ruleN' in H.
    destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
      try (exact (ruleN_sound _ _ _ _ _ _ _ _ _ H H1 H2)); discriminate.
Qed.

(** ** Rules with valid conclusions *)
Definition ruleV4 (t P : Combination) : Combination := ruleVt tableT4 t P.

Theorem ruleV4_sound : forall t P p1 p2 J, ruleV4 t P = RJ p1 p2 J ->
  holdsJ p1 -> holdsJ p2 -> holdsJ J /\ validJ J = true.
Proof.
  intros t P p1 p2 J H. unfold ruleV4, ruleVt in H. cbv zeta in H.
  destruct (validJ (Ro (instT (nthP t tableT4) P))) eqn:V; [|discriminate].
  rewrite H in V. cbn [Ro RJ] in V.
  destruct (tagN t) as [n|] eqn:E.
  - apply tagN_tg in E. subst t. rewrite table_spec4 in H.
    intros H1 H2. split; [exact (ruleN4_sound _ _ _ _ _ H H1 H2)|exact V].
  - rewrite (nthP_tag_none _ _ E) in H. discriminate.
Qed.

(** ** The checker with holes *)
Fixpoint chkHt (tb H c : Combination) : Combination :=
  match c with
  | Fk Lf i => nthP i H
  | Fk (Sm t) (Fk P (Fk c1 c2)) =>
      match ruleVt tb t P with
      | Fk (Fk p1 p2) J => if premOK p1 (chkHt tb H c1) && premOK p2 (chkHt tb H c2) then J else Lf
      | _ => Lf
      end
  | _ => Lf
  end.
Definition chkH (H c : Combination) : Combination := chkHt tableT4 H c.
Definition chkS4 (c : Combination) : Combination := chkH Lf c.
Definition hole (i : nat) : Combination := Fk Lf (tg i).

Lemma chkH_rule : forall H t P c1 c2, chkH H (Fk (Sm t) (Fk P (Fk c1 c2))) =
  match ruleV4 t P with
  | Fk (Fk p1 p2) J => if premOK p1 (chkH H c1) && premOK p2 (chkH H c2) then J else Lf
  | _ => Lf
  end.
Proof. reflexivity. Qed.
Lemma chkH_hole : forall H i, chkH H (hole i) = nthP (tg i) H.
Proof. reflexivity. Qed.

Inductive chkR4 : Combination -> Combination -> Prop :=
| c4_triv : forall c, chkR4 c Lf
| c4_rule : forall t P c1 c2 p1 p2 J, ruleV4 t P = RJ p1 p2 J -> chkR4 c1 p1 -> chkR4 c2 p2 ->
    chkR4 (Fk (Sm t) (Fk P (Fk c1 c2))) J.

Theorem chkR4_sound : forall c J, chkR4 c J -> J = Lf \/ (holdsJ J /\ validJ J = true).
Proof.
  intros c J H. induction H; [left; reflexivity|right].
  assert (K1 : holdsJ p1) by (destruct IHchkR4_1 as [->|[K _]]; [exact I|exact K]).
  assert (K2 : holdsJ p2) by (destruct IHchkR4_2 as [->|[K _]]; [exact I|exact K]).
  exact (ruleV4_sound _ _ _ _ _ H K1 K2).
Qed.

Lemma premOK_chkR4 : forall p c r, premOK p r = true -> chkR4 c r -> chkR4 c p.
Proof.
  intros p c r H Hr. destruct p as [|u|u v]; [apply c4_triv| |];
  cbn [premOK] in H; apply ceq_true in H; subst; exact Hr.
Qed.

Theorem chkS4_chkR4 : forall c, chkR4 c (chkS4 c).
Proof.
  fix IH 1. intros c.
  destruct c as [| |t b]; [apply c4_triv|apply c4_triv|].
  destruct t as [|t|t1 t2]; [unfold chkS4, chkH; cbn [chkHt]; rewrite nthP_Lf; apply c4_triv| |apply c4_triv].
  destruct b as [| |P cs]; [apply c4_triv|apply c4_triv|].
  destruct cs as [| |c1 c2]; [apply c4_triv|apply c4_triv|].
  unfold chkS4. rewrite chkH_rule. fold (chkS4 c1) (chkS4 c2).
  destruct (ruleV4 t P) as [| |[| |p1 p2] J] eqn:E; try apply c4_triv.
  destruct (premOK p1 (chkS4 c1)) eqn:E1; [|apply c4_triv].
  destruct (premOK p2 (chkS4 c2)) eqn:E2; [|apply c4_triv]. cbn [andb].
  eapply c4_rule; [exact E|eapply premOK_chkR4; [exact E1|apply IH]|eapply premOK_chkR4; [exact E2|apply IH]].
Qed.

Corollary chkS4_agree : forall c s f g, chkS4 c = EqJ s f g -> agreeS s f g /\ validS s = true.
Proof.
  intros c s f g H. destruct (chkR4_sound _ _ (chkS4_chkR4 c)) as [E|[K V]]; rewrite H in *; [discriminate|].
  exact (conj K V).
Qed.
Corollary chkS4_tot : forall c s M s2, chkS4 c = TotJ s M s2 -> totS s M s2.
Proof.
  intros c s M s2 H. destruct (chkR4_sound _ _ (chkS4_chkR4 c)) as [E|[K V]]; rewrite H in *; [discriminate|exact K].
Qed.
Corollary chkS4_sound : forall c, chkS4 c = Lf \/ (holdsJ (chkS4 c) /\ validJ (chkS4 c) = true).
Proof. intros c. exact (chkR4_sound _ _ (chkS4_chkR4 c)). Qed.

(** ** Conservativity: everything r101's checker accepts, chkS4 accepts with the same judgement. *)
Lemma ruleV4_ext : forall t P, ruleV t P <> Lf -> ruleV4 t P = ruleV t P.
Proof.
  intros t P H. unfold ruleV4, ruleVt, ruleV in *. cbv zeta in *.
  destruct (tagN t) as [n|] eqn:E.
  - apply tagN_tg in E. subst t. rewrite table_spec4. rewrite table_spec in *. unfold ruleN4.
    destruct (Nat.eqb n 19) eqn:E19; [|reflexivity].
    apply Nat.eqb_eq in E19. subst n. exfalso. apply H. reflexivity.
  - rewrite !(nthP_tag_none _ _ E) in *. exfalso. apply H. reflexivity.
Qed.

Lemma premOK_eq : forall p r, premOK p r = true -> p = Lf \/ r = p.
Proof. intros [|u|u v] r H; [left; reflexivity|right; apply ceq_true, H|right; apply ceq_true, H]. Qed.

Theorem chkS4_extends : forall c, chkS' c <> Lf -> chkS4 c = chkS' c.
Proof.
  fix IH 1. intros c Hc.
  destruct c as [| |t b]; [exfalso; apply Hc; reflexivity|exfalso; apply Hc; reflexivity|].
  destruct t as [|t|t1 t2]; [exfalso; apply Hc; reflexivity| |exfalso; apply Hc; reflexivity].
  destruct b as [| |P cs]; [exfalso; apply Hc; reflexivity|exfalso; apply Hc; reflexivity|].
  destruct cs as [| |c1 c2]; [exfalso; apply Hc; reflexivity|exfalso; apply Hc; reflexivity|].
  unfold chkS4. rewrite chkH_rule. fold (chkS4 c1) (chkS4 c2). cbn [chkS'] in Hc |- *.
  destruct (ruleV t P) as [| |[| |p1 p2] J] eqn:E; try (exfalso; apply Hc; reflexivity).
  rewrite (ruleV4_ext t P) by (rewrite E; discriminate). rewrite E.
  destruct (premOK p1 (chkS' c1)) eqn:E1; [|exfalso; apply Hc; reflexivity].
  destruct (premOK p2 (chkS' c2)) eqn:E2; [|exfalso; apply Hc; reflexivity].
  assert (P1 : premOK p1 (chkS4 c1) = true).
  { destruct p1 as [|u|u v]; [reflexivity| |]; apply premOK_eq in E1 as [X|Ep]; try discriminate X;
      rewrite (IH c1) by (rewrite Ep; discriminate); rewrite Ep; apply premOK_self. }
  assert (P2 : premOK p2 (chkS4 c2) = true).
  { destruct p2 as [|u|u v]; [reflexivity| |]; apply premOK_eq in E2 as [X|Ep]; try discriminate X;
      rewrite (IH c2) by (rewrite Ep; discriminate); rewrite Ep; apply premOK_self. }
  rewrite P1, P2. reflexivity.
Qed.

(** ** The r102 and r108 certificates, re-checked under chkS4 *)
Lemma cert_x0_check4 : chkS4 cert_x0' = EqJ sN 'I plus0N. Proof. vm_compute. reflexivity. Qed.
Lemma cert_at1_check4 : chkS4 (crt pf_x0'_at1) = EqJ sU (comp 'I one_map) (comp plus0N one_map).
Proof. vm_compute. reflexivity. Qed.
Lemma notnot_check4 : chkS4 (crt pf_notnot) = EqJ sB (comp notB notB) 'I. Proof. vm_compute. reflexivity. Qed.
Lemma cP1_check4 : chkS4 cP1 = ThmJ sB P1. Proof. vm_compute. reflexivity. Qed.
Lemma cP2_check4 : chkS4 cP2 = ThmJ sB P2. Proof. vm_compute. reflexivity. Qed.
Lemma tQ1_check4 : chkS4 tQ1 = PropJ sB Q1. Proof. vm_compute. reflexivity. Qed.
Lemma cQ1_check4 : chkS4 cQ1 = ThmJ sB Q1. Proof. vm_compute. reflexivity. Qed.
Lemma cAnd_check4 : chkS4 cAnd = ThmJ sB (andP P1 Q1). Proof. vm_compute. reflexivity. Qed.
Lemma cTN_check4 : chkS4 cTN = ThmJ sN T. Proof. vm_compute. reflexivity. Qed.
Lemma cPN_check4 : chkS4 cPN = ThmJ sN PN. Proof. vm_compute. reflexivity. Qed.
Lemma c_eqrefl_check4 : chkS4 (crt c_eqrefl) = ThmJ sB (eqP 'I 'I). Proof. vm_compute. reflexivity. Qed.
(** the refusals stay refusals *)
Lemma trans_mismatch_refused4 : chkS4 (rl 2 [sN; 'I; plus0N; plus0N] cert_x0' cert_x0') = Lf.
Proof. vm_compute. reflexivity. Qed.
Lemma instance_refused4 : chkS4 (rl 5 [sU; 'K1 tt; sN; 'I; plus0N] cert_x0' (crt (t_const 28 sU tt sB))) = Lf.
Proof. vm_compute. reflexivity. Qed.
Lemma invalid_sort_refused4 : chkS4 (crt (p_refl (Sm (Sm (Sm (Sm Lf)))) 'I)) = Lf.
Proof. vm_compute. reflexivity. Qed.
Lemma andI_sorts_refused4 : chkS4 (andI_cert sB P1 T cP1 cTN) = Lf. Proof. vm_compute. reflexivity. Qed.
Lemma mp_no_tot_refused4 : chkS4 (mp_cert sB P1 Q1 cP1 cP2 Lf) = Lf. Proof. vm_compute. reflexivity. Qed.

(** ** Single rules under chkH, for any hole judgements H *)
Lemma rl4_ok : forall H n ps c1 c2 p1 p2 J,
  ruleN4 n (tup ps) = RJ p1 p2 J -> validJ J = true ->
  premOK p1 (chkH H c1) = true -> premOK p2 (chkH H c2) = true -> chkH H (rl n ps c1 c2) = J.
Proof.
  intros H n ps c1 c2 p1 p2 J E V H1 H2. unfold rl. rewrite chkH_rule. unfold ruleV4, ruleVt.
  rewrite table_spec4, E. unfold RJ. cbn [functions.right_of]. rewrite V.
  change ((if premOK p1 (chkH H c1) && premOK p2 (chkH H c2) then J else Lf) = J).
  rewrite H1, H2. reflexivity.
Qed.

Lemma rl4_Lf1 : forall H n ps c1 c2,
  (forall p1 p2 J, ruleN4 n (tup ps) = RJ p1 p2 J -> premOK p1 (chkH H c1) = false) ->
  chkH H (rl n ps c1 c2) = Lf.
Proof.
  intros H n ps c1 c2 K. unfold rl. rewrite chkH_rule. unfold ruleV4, ruleVt.
  rewrite table_spec4. cbv zeta.
  destruct (ruleN4 n (tup ps)) as [| |[| |p1 p2] J] eqn:E; cbn [functions.right_of];
    repeat match goal with |- context [if validJ ?x then _ else _] => destruct (validJ x) end;
    cbv beta iota; try reflexivity.
  rewrite (K _ _ _ eq_refl). reflexivity.
Qed.
Lemma rl4_Lf2 : forall H n ps c1 c2,
  (forall p1 p2 J, ruleN4 n (tup ps) = RJ p1 p2 J -> premOK p2 (chkH H c2) = false) ->
  chkH H (rl n ps c1 c2) = Lf.
Proof.
  intros H n ps c1 c2 K. unfold rl. rewrite chkH_rule. unfold ruleV4, ruleVt.
  rewrite table_spec4. cbv zeta.
  destruct (ruleN4 n (tup ps)) as [| |[| |p1 p2] J] eqn:E; cbn [functions.right_of];
    repeat match goal with |- context [if validJ ?x then _ else _] => destruct (validJ x) end;
    cbv beta iota; try reflexivity.
  rewrite (K _ _ _ eq_refl), andb_false_r. reflexivity.
Qed.
Lemma premOK_ne : forall p r, p <> Lf -> r <> p -> premOK p r = false.
Proof.
  intros [|u|u v] r H1 H2; [contradiction H1; reflexivity| |];
  cbn [premOK]; destruct (ceq r _) eqn:E; try reflexivity; apply ceq_true in E; contradiction.
Qed.

(** rule 19 *)
Definition c_bcTpr (s G H M : Combination) : Combination := rl 19 [s; G; H; M] Lf Lf.

Section Rules4.
Variables (Hs s f g h u M p q G H' c c1 c2 ct : Combination).
Hypothesis V : validS s = true.

Lemma c_sym4_ok : chkH Hs c = EqJ s f g -> chkH Hs (c_sym s f g c) = EqJ s g f.
Proof. intro E. eapply rl4_ok; [reflexivity|exact V|rewrite E; apply premOK_self|reflexivity]. Qed.
Lemma c_trans4_ok : chkH Hs c1 = EqJ s f g -> chkH Hs c2 = EqJ s g h -> chkH Hs (c_trans s f g h c1 c2) = EqJ s f h.
Proof. intros E1 E2. eapply rl4_ok; [reflexivity|exact V|rewrite E1; apply premOK_self|rewrite E2; apply premOK_self]. Qed.
Lemma c_congSL4_ok : chkH Hs c = EqJ s f g -> chkH Hs (c_congSL s f g u c) = EqJ s ('S2[f, u]) ('S2[g, u]).
Proof. intro E. eapply rl4_ok; [reflexivity|exact V|rewrite E; apply premOK_self|reflexivity]. Qed.
Lemma c_congSR4_ok : chkH Hs c = EqJ s f g -> chkH Hs (c_congSR s u f g c) = EqJ s ('S2[u, f]) ('S2[u, g]).
Proof. intro E. eapply rl4_ok; [reflexivity|exact V|rewrite E; apply premOK_self|reflexivity]. Qed.
Lemma c_law1_4_ok : chkH Hs (c_law1 s f) = EqJ s (comp 'I f) f.
Proof. eapply rl4_ok; [reflexivity|exact V|reflexivity|reflexivity]. Qed.
Lemma c_bcTpr4_ok : chkH Hs (c_bcTpr s G H' M) = EqJ s (comp (bcase G H') (pr T M)) (comp G M).
Proof. eapply rl4_ok; [reflexivity|exact V|reflexivity|reflexivity]. Qed.
End Rules4.
Lemma c_prL4_ok : forall Hs s p q c1, validS s = true ->
  chkH Hs c1 = ThmJ s p -> chkH Hs (c_prL s p q c1) = EqJ s (pr p q) (pr T q).
Proof. intros Hs s p q c1 V E. apply c_congSL4_ok; [exact V|]. apply c_congSR4_ok; [exact V|exact E]. Qed.

(** ** Derived rules with rule 19 *)
(** Modus ponens, two premises: from p = T and impB o pr p q = T, q = T. *)
Definition mp_cert4 (s p q c1 c2 : Combination) : Combination :=
  let m3 := c_congSR s ('K1 impB) (pr p q) (pr T q) (c_prL s p q c1) in
  let m4 := c_trans s (impP T q) (impP p q) T (c_sym s (impP p q) (impP T q) m3) c2 in
  let m6 := c_trans s (impP T q) (comp 'I q) q (c_bcTpr s 'I ('K1 tt) q) (c_law1 s q) in
  c_trans s q (impP T q) T (c_sym s (impP T q) q m6) m4.

Theorem mp_cert4_okH : forall Hs s p q c1 c2, validS s = true ->
  chkH Hs c1 = ThmJ s p -> chkH Hs c2 = ThmJ s (impP p q) -> chkH Hs (mp_cert4 s p q c1 c2) = ThmJ s q.
Proof.
  intros Hs s p q c1 c2 V E1 E2. unfold mp_cert4.
  eapply c_trans4_ok; [exact V|apply c_sym4_ok; [exact V|]|].
  - eapply c_trans4_ok; [exact V|apply c_bcTpr4_ok, V|apply c_law1_4_ok, V].
  - eapply c_trans4_ok; [exact V|apply c_sym4_ok; [exact V|]|exact E2].
    apply c_congSR4_ok; [exact V|]. apply c_prL4_ok; [exact V|exact E1].
Qed.

Theorem mp_cert4_ok : forall s p q c1 c2,
  chkS4 c1 = ThmJ s p -> chkS4 c2 = ThmJ s (impP p q) -> chkS4 (mp_cert4 s p q c1 c2) = ThmJ s q.
Proof.
  intros s p q c1 c2 E1 E2. apply mp_cert4_okH; [exact (proj2 (chkS4_agree _ _ _ _ E1))|exact E1|exact E2].
Qed.

(** Conjunction introduction with rule 19. *)
Definition andI_cert4 (s p q c1 c2 : Combination) : Combination :=
  let m2 := c_trans s (pr p q) (pr T q) (pr T T) (c_prL s p q c1) (c_congSR s ('S2[KP, T]) q T c2) in
  let m3 := c_congSR s ('K1 andB) (pr p q) (pr T T) m2 in
  let m5 := c_trans s (andP T T) (comp 'I T) T (c_bcTpr s 'I ('K1 ff) T) (c_law1 s T) in
  c_trans s (andP p q) (andP T T) T m3 m5.

Theorem andI_cert4_okH : forall Hs s p q c1 c2, validS s = true ->
  chkH Hs c1 = ThmJ s p -> chkH Hs c2 = ThmJ s q -> chkH Hs (andI_cert4 s p q c1 c2) = ThmJ s (andP p q).
Proof.
  intros Hs s p q c1 c2 V E1 E2. unfold andI_cert4.
  eapply c_trans4_ok; [exact V| |].
  - apply c_congSR4_ok; [exact V|]. eapply c_trans4_ok; [exact V|apply c_prL4_ok; [exact V|exact E1]|].
    apply c_congSR4_ok; [exact V|exact E2].
  - eapply c_trans4_ok; [exact V|apply c_bcTpr4_ok, V|apply c_law1_4_ok, V].
Qed.

Theorem andI_cert4_ok : forall s p q c1 c2,
  chkS4 c1 = ThmJ s p -> chkS4 c2 = ThmJ s q -> chkS4 (andI_cert4 s p q c1 c2) = ThmJ s (andP p q).
Proof.
  intros s p q c1 c2 E1 E2. apply andI_cert4_okH; [exact (proj2 (chkS4_agree _ _ _ _ E1))|exact E1|exact E2].
Qed.

(** ** Examples *)
Definition cQ1_4 : Combination := mp_cert4 sB P1 Q1 cP1 cP2.
Theorem mp_example4 : chkS4 cQ1_4 = ThmJ sB Q1.
Proof. exact (mp_cert4_ok _ _ _ _ _ cP1_check4 cP2_check4). Qed.
Lemma mp_example4_vm : chkS4 cQ1_4 = ThmJ sB Q1. Proof. vm_compute. reflexivity. Qed.
Definition cAnd4 : Combination := andI_cert4 sB P1 Q1 cP1 cQ1_4.
Theorem andI_example4 : chkS4 cAnd4 = ThmJ sB (andP P1 Q1).
Proof. exact (andI_cert4_ok _ _ _ _ _ cP1_check4 mp_example4). Qed.
Lemma andI_example4_vm : chkS4 cAnd4 = ThmJ sB (andP P1 Q1). Proof. vm_compute. reflexivity. Qed.
(** refusals: antecedent mismatch (q = P1, but the implication is P1 => Q1), sorts differ *)
Lemma mp4_mismatch_refused : chkS4 (mp_cert4 sB Q1 Q1 cP1 cP2) = Lf. Proof. vm_compute. reflexivity. Qed.
Lemma andI4_sorts_refused : chkS4 (andI_cert4 sB P1 T cP1 cTN) = Lf. Proof. vm_compute. reflexivity. Qed.

Eval vm_compute in [(nrules cQ1_4, nsize cQ1_4); (nrules cAnd4, nsize cAnd4);
  (nrules (mp_cert4 sB P1 Q1 Lf Lf), nsize (mp_cert4 sB P1 Q1 Lf Lf));
  (nrules (andI_cert4 sB P1 Q1 Lf Lf), nsize (andI_cert4 sB P1 Q1 Lf Lf)); (0%N, nsize tableT4)].

Definition r109_results := (table_spec4, ruleV4_sound, chkR4_sound, chkS4_chkR4, chkS4_agree, chkS4_tot,
  chkS4_sound, ruleV4_ext, chkS4_extends,
  (cert_x0_check4, cert_at1_check4, notnot_check4, cP1_check4, cP2_check4, tQ1_check4,
   cQ1_check4, cAnd_check4, cTN_check4, cPN_check4, c_eqrefl_check4),
  (trans_mismatch_refused4, instance_refused4, invalid_sort_refused4, andI_sorts_refused4, mp_no_tot_refused4),
  rl4_ok, rl4_Lf1, rl4_Lf2, mp_cert4_okH, mp_cert4_ok, andI_cert4_okH, andI_cert4_ok,
  mp_example4, mp_example4_vm, andI_example4, andI_example4_vm, mp4_mismatch_refused, andI4_sorts_refused).
Print Assumptions r109_results.
