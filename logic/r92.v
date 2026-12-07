(** * r92 (2026-12-04): a certificate checker for equations between
    tree-calculus programs themselves, sound for symmetric agreement.
    agree f g : at every numeral, f and g return the same value, or both diverge.
    chkP reads a certificate (a tree) and returns the pair (f, g) it proves.
    Rules: refl, sym, trans, three laws, congruence on the left, congruence on
    the right with sucp, induction by uniqueness of recursion.
    Finding: r1's natrec (m19) diverges at every argument, so r1's rec[u,s]
    and plus0 return nowhere; the one-directional results of r1/r3/r4 about
    plus0 hold vacuously, and I does not agree with plus0.  The induction
    rule therefore uses recT, built on a terminating recursor R. *)
From Stdlib Require Import String List Bool Arith Lia.
From Stdlib Require Import RelationClasses.
Open Scope string_scope.
From BigStep Require Import tree typing soundness booleans department.
From Meta Require m19.
From Reflect Require Import r1.

Local Ltac fwd := split2; evaluate2; repeat first [eassumption | progress evaluate2].
Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.

(** ** The relation *)
Definition agree (f g : Combination) : Prop :=
  forall n w, f @ numeral n ==> w <-> g @ numeral n ==> w.

Lemma agree_refl : forall f, agree f f. Proof. intros f n w. tauto. Qed.
Lemma agree_sym : forall f g, agree f g -> agree g f.
Proof. intros f g H n w. symmetry. apply H. Qed.
Lemma agree_trans : forall f g h, agree f g -> agree g h -> agree f h.
Proof. intros f g h H1 H2 n w. rewrite (H1 n w). apply H2. Qed.
Instance agree_equiv : Equivalence agree.
Proof. split; [exact agree_refl|exact agree_sym|exact agree_trans]. Qed.

(** ** r1's natrec diverges at every argument *)
(** natrec_body computes the recursive call  self u f  as soon as u and f
    arrive: star eta-reduces  \m. self u f m  to  self u f.  So natrec @ u
    calls natrec @ u, and never returns. *)
Ltac inv_evaln := repeat match goal with
  | H : evaln _ (Sm _) _ |- _ => inv_out H
  | H : evaln _ (Fk (Fk _ _) _) _ |- _ => inv_out H
  | H : evaln _ (Fk (Sm _) (Fk _ _)) _ |- _ => inv_out H
  | H : evaln _ (Fk (Sm Lf) (Sm _)) _ |- _ => inv_out H
  | H : evaln _ (Fk (Sm (Sm _)) (Sm _)) _ |- _ => inv_out H
  | H : evaln _ (Fk (Sm (Fk Lf _)) (Sm _)) _ |- _ => inv_out H
  | H : evaln _ (Fk (Sm (Fk (Sm _) _)) (Sm _)) _ |- _ => inv_out H
  | H : evaln _ (Fk (Sm (Fk (Fk _ _) _)) (Sm _)) _ |- _ => inv_out H
  end.
Lemma natrec_body_self : forall N k u w, evaln k (m19.natrec_body @ N @r u) w ->
  exists j w', j < k /\ evaln j (N @ u) w'.
Proof. intros N k u w H. unfold m19.natrec_body in H. inv_evaln. do 2 eexists; split; [|eassumption]. lia. Qed.
Lemma Z_evaln_inv : forall B k x w, evaln k (Z B @ x) w -> exists j, j < k /\ evaln j (B @ Z B @r x) w.
Proof.
  intros B k x w H. unfold Z, wait1, self_apply in H. inv_evaln.
  match goal with H1 : evaln ?n1 (Fk (Sm _) (Sm _)) ?a, H2 : evaln ?n2 (Fk (Sm ?a) (Sm _)) _ |- _ =>
    exists (S (Nat.max n1 n2)); split; [lia|];
    eapply evaln_appl; [eapply evaln_mono; [exact H1|lia]|eapply evaln_mono; [exact H2|lia]] end.
Qed.
Theorem natrec_diverges : forall u w, ~ m19.natrec @ u ==> w.
Proof.
  intros u w H. destruct (eval_evaln _ _ H) as [k Hk]. clear H. revert w Hk.
  induction k as [k IH] using (well_founded_induction lt_wf). intros w Hk.
  unfold m19.natrec in Hk. apply Z_evaln_inv in Hk as [j [Hj Hk]].
  apply natrec_body_self in Hk as [j' [w' [Hj' Hk]]]. exact (IH j' ltac:(lia) w' Hk).
Qed.
Theorem rec_diverges : forall u s x w, ~ rec u s @ x ==> w.
Proof.
  intros u s x w H. apply rec_inv in H. destruct (appl_inv _ _ _ _ H) as [p [Hp _]].
  destruct (app2_inv _ _ _ _ Hp) as [q [Hq _]]. exact (natrec_diverges _ _ Hq).
Qed.
(** So r1's plus0 returns nowhere, and it does not agree with I. *)
Theorem not_agree_I_plus0_r1 : ~ agree 'I plus0.
Proof. intros H. apply (rec_diverges zero ('K1 m19.sucp) (numeral 0) (numeral 0)), (H 0), I_eval. Qed.

(** ** A terminating recursor *)
(** recT_body takes the numeral first, so the recursive call  self m u f
    waits for m. *)
Definition recT_body : Combination := Eval vm_compute in to_tree
  (star "self" (star "n" (star "u" (star "f"
    (Ref "n" @@ (Ref "u" ''* star "m" (Ref "f" @@ Ref "m" @@ (Ref "self" @@ Ref "m" @@ Ref "u" @@ Ref "f")))))))).
Definition R : Combination := Z recT_body.
Lemma R_fold : forall n u f w, recT_body @ R @r n @r u @r f ==> w -> R @ n @r u @r f ==> w.
Proof.
  intros n u f w H.
  destruct (appl_inv _ _ _ _ H) as [p [Hp Hw]]. destruct (appl_inv _ _ _ _ Hp) as [q [Hq Hp']].
  assert (Hn : R @ n ==> q) by (unfold R; apply Z_unfold; exact Hq).
  eapply eval_appl; [eapply eval_appl; [exact Hn|exact Hp']|exact Hw].
Qed.
Lemma R_unfold : forall n u f w, R @ n @r u @r f ==> w -> recT_body @ R @r n @r u @r f ==> w.
Proof.
  intros n u f w H.
  destruct (appl_inv _ _ _ _ H) as [p [Hp Hw]]. destruct (app2_inv _ _ _ _ Hp) as [q [Hq Hp']].
  unfold R in Hq. apply Z_unfold_inv in Hq. change (Z recT_body) with R in Hq.
  eapply eval_appl; [eapply eval_appl; [exact Hq|exact Hp']|exact Hw].
Qed.
Local Opaque R.
Lemma R_zero : forall u f, R @ zero @r u @r f ==> u.
Proof. intros u f. apply R_fold. unfold recT_body, zero. fwd. Qed.
Lemma R_succ : forall u f m acc p w,
  R @ m @r u @r f ==> acc -> f @ m ==> p -> p @ acc ==> w -> R @ succ m @r u @r f ==> w.
Proof. intros u f m acc p w H1 H2 H3.
  destruct (appl_inv _ _ _ _ H1) as [q2 [Hq2 Hacc]]. destruct (app2_inv _ _ _ _ Hq2) as [q1 [Hq1 Hq2']].
  apply R_fold. unfold recT_body, succ. fwd. Qed.
Lemma R_zero_inv : forall u f w, R @ zero @r u @r f ==> w -> w = u.
Proof. intros u f w H. apply R_unfold in H. unfold recT_body, zero in H. crunch; crunch; detx; reflexivity. Qed.
Lemma R_succ_inv : forall u f m w, R @ succ m @r u @r f ==> w ->
  exists acc p, R @ m @r u @r f ==> acc /\ f @ m ==> p /\ p @ acc ==> w.
Proof.
  intros u f m w H. apply R_unfold in H. unfold recT_body, succ in H. crunch; crunch; crunch; detx.
  do 2 eexists; split; [eapply eval_appl; [eapply app2; eassumption|eassumption]|split; eassumption].
Qed.

(** recT[u,s] behaves as  x |-> R x u s, and u and s can be read off. *)
Definition recT (u s : Combination) : Combination := 'S2['S2['S2['K1 R, 'I], 'K1 u], 'K1 s].
Lemma recT_iff : forall u s x w, recT u s @ x ==> w <-> R @ x @r u @r s ==> w.
Proof.
  intros u s x w. split; intros H.
  - unfold recT in H. destruct (S2_inv _ _ _ _ H) as [p [q [Hp [Hq Hpq]]]]. det Hq (eval_k s x).
    destruct (S2_inv _ _ _ _ Hp) as [p1 [p2 [Hp1 [Hp2 Hp12]]]]. det Hp2 (eval_k u x).
    destruct (S2_inv _ _ _ _ Hp1) as [n1 [n2 [Hn1 [Hn2 Hn12]]]]. det Hn1 (eval_k R x). det Hn2 (I_eval x).
    eapply eval_appl; [eapply eval_appl; [exact Hn12|exact Hp12]|exact Hpq].
  - destruct (appl_inv _ _ _ _ H) as [p [Hp Hw]]. destruct (app2_inv _ _ _ _ Hp) as [q [Hq Hp']].
    unfold recT. eapply S2_fwd; [|apply eval_k|exact Hw].
    eapply S2_fwd; [|apply eval_k|exact Hp']. eapply S2_fwd; [apply eval_k|apply I_eval|exact Hq].
Qed.
Definition as_recT (b : Combination) : option (Combination * Combination) :=
  match b with
  | Fk (Sm (Fk (Sm (Fk (Sm (Fk Lf r)) i)) (Fk Lf u))) (Fk Lf s) =>
      if ceq r R && ceq i 'I then Some (u, s) else None
  | _ => None
  end.
Lemma as_recT_some : forall b u s, as_recT b = Some (u, s) -> b = recT u s.
Proof.
  intros b u s H. unfold as_recT in H.
  repeat match type of H with
  | context [match ?x with _ => _ end] => lazymatch type of x with Combination => destruct x; try discriminate end
  end.
  destruct (ceq _ R) eqn:E1; [|discriminate]. destruct (ceq _ 'I) eqn:E2; [|discriminate].
  apply ceq_true in E1; apply ceq_true in E2. injection H as <- <-. subst. reflexivity.
Qed.

(** ** Laws: combinator identities that hold at every argument *)
(** law 0: S (K a) I = a.   law 1: S (K I) a = a.
    law 2: rec[u,s] o succ = S s rec[u,s]  (unfolding at a successor). *)
Definition law0 (e : Combination) : option Combination :=
  match e with Fk (Sm (Fk Lf a)) i => if ceq i 'I then Some a else None | _ => None end.
Definition law1 (e : Combination) : option Combination :=
  match e with Fk (Sm (Fk Lf i)) a => if ceq i 'I then Some a else None | _ => None end.
Definition law2 (e : Combination) : option Combination :=
  match e with
  | Fk (Sm (Fk Lf r)) k =>
      if ceq k m19.sucp then match as_recT r with Some (_, s) => Some ('S2[s, r]) | None => None end else None
  | _ => None
  end.
Definition law (t e : Combination) : option Combination :=
  match t with Lf => law0 e | Sm Lf => law1 e | Sm (Sm Lf) => law2 e | _ => None end.

Lemma law0_sound : forall e r, law0 e = Some r -> norm e = r.
Proof.
  intros e r H. destruct e as [| |x i]; try discriminate. destruct x as [|y|]; try discriminate.
  destruct y as [| |l a]; try discriminate. destruct l; try discriminate. cbn in H |- *.
  destruct (ceq i 'I); congruence.
Qed.
Lemma law1_sound : forall e r, law1 e = Some r -> norm e = r.
Proof.
  intros e r H. destruct e as [| |x a]; try discriminate. destruct x as [|y|]; try discriminate.
  destruct y as [| |l i]; try discriminate. destruct l; try discriminate. cbn [law1] in H.
  destruct (ceq i 'I) eqn:E; [|discriminate]. injection H as <-. apply ceq_true in E. subst i.
  cbn [norm]. destruct (ceq a 'I) eqn:E2; [apply ceq_true in E2; congruence|].
  rewrite (proj2 (ceq_iff 'I 'I) eq_refl). reflexivity.
Qed.
Lemma agree_of_norm : forall e r, norm e = r -> agree e r.
Proof. intros e r <- n w. symmetry. apply norm_iff. Qed.

Lemma law2_agree : forall u s, agree ('S2['K1 (recT u s), m19.sucp]) ('S2[s, recT u s]).
Proof.
  intros u s n w. split; intros H.
  - destruct (S2_inv _ _ _ _ H) as [p [q [Hp [Hq Hpq]]]]. det Hp (eval_k (recT u s) (numeral n)).
    det Hq (m19.sucp_eval (numeral n)). apply recT_iff in Hpq.
    destruct (R_succ_inv _ _ _ _ Hpq) as [acc [p1 [Hacc [Hp1 Hpw]]]].
    eapply S2_fwd; [exact Hp1|apply recT_iff, Hacc|exact Hpw].
  - destruct (S2_inv _ _ _ _ H) as [p [acc [Hp [Hacc Hpw]]]]. apply recT_iff in Hacc.
    eapply S2_fwd; [apply eval_k|apply m19.sucp_eval|]. apply recT_iff. eapply R_succ; eassumption.
Qed.
Lemma law2_sound : forall e r, law2 e = Some r -> agree e r.
Proof.
  intros e r H. destruct e as [| |x k]; try discriminate. destruct x as [|y|]; try discriminate.
  destruct y as [| |l rr]; try discriminate. destruct l; try discriminate. cbn [law2] in H.
  destruct (ceq k m19.sucp) eqn:E; [|discriminate]. apply ceq_true in E. subst k.
  destruct (as_recT rr) as [[u s]|] eqn:Er; [|discriminate]. injection H as <-.
  apply as_recT_some in Er. subst rr. apply law2_agree.
Qed.
Lemma law_sound : forall t e r, law t e = Some r -> agree e r.
Proof.
  intros t e r H. destruct t as [|[|[| |]|]|]; try discriminate; cbn [law] in H.
  - apply agree_of_norm, law0_sound, H.
  - apply agree_of_norm, law1_sound, H.
  - apply law2_sound, H.
Qed.

(** ** Congruences *)
Lemma congL_agree : forall h f g, agree f g -> agree ('S2['K1 h, f]) ('S2['K1 h, g]).
Proof.
  intros h f g H n w. split; intros Hw; destruct (S2_inv _ _ _ _ Hw) as [p [q [Hp [Hq Hpq]]]].
  - det Hp (eval_k h (numeral n)). eapply S2_fwd; [apply eval_k|apply H, Hq|exact Hpq].
  - det Hp (eval_k h (numeral n)). eapply S2_fwd; [apply eval_k|apply H, Hq|exact Hpq].
Qed.
(** Composition on the right, with sucp, which maps numerals to numerals. *)
Lemma congR_agree : forall f g, agree f g -> agree ('S2['K1 f, m19.sucp]) ('S2['K1 g, m19.sucp]).
Proof.
  intros f g H n w. split; intros Hw; destruct (S2_inv _ _ _ _ Hw) as [p [q [Hp [Hq Hpq]]]].
  - det Hp (eval_k f (numeral n)). det Hq (m19.sucp_eval (numeral n)).
    eapply S2_fwd; [apply eval_k|apply m19.sucp_eval|]. apply (H (S n)), Hpq.
  - det Hp (eval_k g (numeral n)). det Hq (m19.sucp_eval (numeral n)).
    eapply S2_fwd; [apply eval_k|apply m19.sucp_eval|]. apply (H (S n)), Hpq.
Qed.

(** ** Induction by uniqueness of recursion, for symmetric agreement *)
Theorem ind_agree : forall f u s, f @ zero ==> u ->
  agree ('S2['K1 f, m19.sucp]) ('S2[s, f]) -> agree f (recT u s).
Proof.
  intros f u s Hbase Hstep.
  enough (K : forall n w, R @ numeral n @r u @r s ==> w <-> f @ numeral n ==> w)
    by (intros n w; rewrite recT_iff; symmetry; apply K).
  intros n; induction n as [|k IHk]; intros w; split; intros Hw.
  - cbn [numeral] in *. pose proof (R_zero_inv _ _ _ Hw) as ->. exact Hbase.
  - cbn [numeral] in *. det Hw Hbase. apply R_zero.
  - cbn [numeral] in Hw |- *. destruct (R_succ_inv _ _ _ _ Hw) as [acc [p [Hacc [Hp Hpw]]]].
    apply (proj1 (IHk acc)) in Hacc.
    assert (Hr : 'S2[s, f] @ numeral k ==> w) by (eapply S2_fwd; eassumption).
    apply (proj2 (Hstep k w)) in Hr.
    destruct (S2_inv _ _ _ _ Hr) as [p1 [q1 [Hp1 [Hq1 Hpq1]]]]. det Hp1 (eval_k f (numeral k)).
    det Hq1 (m19.sucp_eval (numeral k)). exact Hpq1.
  - cbn [numeral] in Hw |- *.
    assert (Hl : 'S2['K1 f, m19.sucp] @ numeral k ==> w)
      by (eapply S2_fwd; [apply eval_k|apply m19.sucp_eval|exact Hw]).
    apply (proj1 (Hstep k w)) in Hl.
    destruct (S2_inv _ _ _ _ Hl) as [p [acc [Hp [Hacc Hpw]]]].
    apply (proj2 (IHk acc)) in Hacc. eapply R_succ; eassumption.
Qed.

(** ** Certificates and the checker *)
(** Certificate shapes, tagged by Sm^k Lf:
      0  Fk tag0 f              refl:  f = f
      1  Fk tag1 c              sym
      2  Fk tag2 (Fk c1 c2)     trans; the middle programs equal as trees
      3  Fk tag3 (Fk t e)       law t at e
      4  Fk tag4 (Fk h c)       congL: S (K h) f = S (K h) g
      5  Fk tag5 c              congR: f o sucp = g o sucp
      6  Fk tag6 c              ind: c proves f o sucp = S s f; base f @ zero ==> u by run;
                                conclusion f = recT[u,s] *)
Definition base_valN (N : nat) (f : Combination) : option Combination := runp N (f @ zero).
Lemma base_valN_sound : forall N f u, base_valN N f = Some u -> f @ zero ==> u.
Proof. intros N f u H. exact (runp_sound N (f @ zero) u H). Qed.
Definition base_val : Combination -> option Combination := base_valN 40.
Lemma base_val_sound : forall f u, base_val f = Some u -> f @ zero ==> u.
Proof. exact (base_valN_sound 40). Qed.

Definition step_shape (l r : Combination) : option (Combination * Combination) :=
  match l, r with
  | Fk (Sm (Fk Lf f)) k, Fk (Sm s) f' => if ceq k m19.sucp && ceq f f' then Some (f, s) else None
  | _, _ => None
  end.
Lemma step_shape_some : forall l r f s, step_shape l r = Some (f, s) ->
  l = 'S2['K1 f, m19.sucp] /\ r = 'S2[s, f].
Proof.
  intros l r f s H. destruct l as [| |x k]; try discriminate. destruct x as [|y|]; try discriminate.
  destruct y as [| |z f0]; try discriminate. destruct z; try discriminate.
  destruct r as [| |y f']; try discriminate. destruct y as [|s0|]; try discriminate.
  cbn [step_shape] in H. destruct (ceq k m19.sucp) eqn:E1; [|discriminate].
  destruct (ceq f0 f') eqn:E2; [|discriminate]. cbn in H. injection H as <- <-.
  apply ceq_true in E1; apply ceq_true in E2. subst. split; reflexivity.
Qed.

Fixpoint chkP (c : Combination) : option (Combination * Combination) :=
  match c with
  | Fk Lf f => Some (f, f)
  | Fk (Sm Lf) c1 => match chkP c1 with Some (f, g) => Some (g, f) | None => None end
  | Fk (Sm (Sm Lf)) (Fk c1 c2) =>
      match chkP c1, chkP c2 with
      | Some (f, g), Some (g', h) => if ceq g g' then Some (f, h) else None
      | _, _ => None
      end
  | Fk (Sm (Sm (Sm Lf))) (Fk t e) => match law t e with Some r => Some (e, r) | None => None end
  | Fk (Sm (Sm (Sm (Sm Lf)))) (Fk h c1) =>
      match chkP c1 with Some (f, g) => Some ('S2['K1 h, f], 'S2['K1 h, g]) | None => None end
  | Fk (Sm (Sm (Sm (Sm (Sm Lf))))) c1 =>
      match chkP c1 with Some (f, g) => Some ('S2['K1 f, m19.sucp], 'S2['K1 g, m19.sucp]) | None => None end
  | Fk (Sm (Sm (Sm (Sm (Sm (Sm Lf)))))) c1 =>
      match chkP c1 with
      | Some (l, r) =>
          match step_shape l r with
          | Some (f, s) => match base_val f with Some u => Some (f, recT u s) | None => None end
          | None => None
          end
      | None => None
      end
  | _ => None
  end.

(** ** Soundness *)
Theorem chkP_sound : forall c f g, chkP c = Some (f, g) -> agree f g.
Proof.
  fix IH 1. intros c f g H.
  Local Ltac dz H := try (cbn [chkP] in H; discriminate).
  destruct c as [| |t b]; dz H. destruct t as [|t1|]; dz H.
  { (* refl *) cbn [chkP] in H. injection H as <- <-. apply agree_refl. }
  destruct t1 as [|t2|]; dz H.
  { (* sym *) cbn [chkP] in H. destruct (chkP b) as [[f1 g1]|] eqn:E; [|discriminate].
    injection H as <- <-. apply agree_sym, (IH b _ _ E). }
  destruct t2 as [|t3|]; dz H.
  { (* trans *) destruct b as [| |c1 c2]; dz H. cbn [chkP] in H.
    destruct (chkP c1) as [[f1 g1]|] eqn:E1; [|discriminate].
    destruct (chkP c2) as [[g2 h2]|] eqn:E2; [|discriminate].
    destruct (ceq g1 g2) eqn:Eg; [|discriminate]. apply ceq_true in Eg. subst g2.
    injection H as <- <-. exact (agree_trans _ _ _ (IH c1 _ _ E1) (IH c2 _ _ E2)). }
  destruct t3 as [|t4|]; dz H.
  { (* law *) destruct b as [| |t e]; dz H. cbn [chkP] in H.
    destruct (law t e) as [r|] eqn:E; [|discriminate]. injection H as <- <-. exact (law_sound _ _ _ E). }
  destruct t4 as [|t5|]; dz H.
  { (* congL *) destruct b as [| |h c1]; dz H. cbn [chkP] in H.
    destruct (chkP c1) as [[f1 g1]|] eqn:E; [|discriminate]. injection H as <- <-.
    apply congL_agree, (IH c1 _ _ E). }
  destruct t5 as [|t6|]; dz H.
  { (* congR *) cbn [chkP] in H. destruct (chkP b) as [[f1 g1]|] eqn:E; [|discriminate].
    injection H as <- <-. apply congR_agree, (IH b _ _ E). }
  destruct t6 as [|t7|]; dz H.
  { (* ind *) cbn [chkP] in H. destruct (chkP b) as [[l r]|] eqn:E; [|discriminate].
    destruct (step_shape l r) as [[f1 s]|] eqn:Es; [|discriminate].
    destruct (base_val f1) as [u|] eqn:Eu; [|discriminate]. injection H as <- <-.
    apply step_shape_some in Es as [-> ->].
    apply ind_agree; [apply base_val_sound, Eu|exact (IH b _ _ E)]. }
Qed.

(** ** Certificate builders *)
Definition tg (k : nat) : Combination := Nat.iter k Sm Lf.
Definition c_refl f := Fk (tg 0) f.
Definition c_sym c := Fk (tg 1) c.
Definition c_trans c1 c2 := Fk (tg 2) (Fk c1 c2).
Definition c_law t e := Fk (tg 3) (Fk (tg t) e).
Definition c_congL h c := Fk (tg 4) (Fk h c).
Definition c_congR c := Fk (tg 5) c.
Definition c_ind c := Fk (tg 6) c.

(** ** Example: x = x + 0 *)
Local Transparent R.
(** x + 0 with + recursive on its first argument, by the terminating recursor. *)
Definition plus0T : Combination := recT zero ('K1 m19.sucp).
(** Step: I o succ = S (K succ) I, by law 1 on the left and law 0 on the right. *)
Definition c_x0 : Combination :=
  c_ind (c_trans (c_law 1 ('S2['K1 'I, m19.sucp])) (c_sym (c_law 0 ('S2['K1 m19.sucp, 'I])))).
Lemma c_x0_check : chkP c_x0 = Some ('I, plus0T).
Proof. vm_compute. reflexivity. Qed.
Theorem x_eq_x_plus_0 : agree 'I plus0T.
Proof. exact (chkP_sound _ _ _ c_x0_check). Qed.

(** ** Example: (x + 1) + 0 = (x + 0) + 1, by unfolding recT at a successor *)
Definition c_unfold : Combination := c_law 2 ('S2['K1 plus0T, m19.sucp]).
Lemma c_unfold_check : chkP c_unfold = Some ('S2['K1 plus0T, m19.sucp], 'S2['K1 m19.sucp, plus0T]).
Proof. vm_compute. reflexivity. Qed.
Theorem plus0_succ_comm : agree ('S2['K1 plus0T, m19.sucp]) ('S2['K1 m19.sucp, plus0T]).
Proof. exact (chkP_sound _ _ _ c_unfold_check). Qed.

(** ** Refusals *)
Lemma plus0T_zero : plus0T @ zero ==> zero.
Proof. apply recT_iff, R_zero. Qed.
(** No certificate proves x + 0 = succ x. *)
Theorem no_cert_plus0_succ : forall c, chkP c <> Some (plus0T, m19.sucp).
Proof.
  intros c H. apply chkP_sound in H. pose proof (proj1 (H 0 zero) plus0T_zero) as Hs. cbn [numeral] in Hs.
  pose proof (eval_deterministic _ _ Hs _ (m19.sucp_eval zero)) as E.
  unfold succ, zero in E. discriminate.
Qed.
(** No certificate proves I = r1's plus0, which diverges. *)
Theorem no_cert_I_plus0_r1 : forall c, chkP c <> Some ('I, plus0).
Proof. intros c H. exact (not_agree_I_plus0_r1 (chkP_sound _ _ _ H)). Qed.

Definition r92_results := (agree_equiv, natrec_diverges, not_agree_I_plus0_r1, chkP_sound, ind_agree,
  x_eq_x_plus_0, plus0_succ_comm, no_cert_plus0_succ, no_cert_I_plus0_r1).
Print Assumptions r92_results.
