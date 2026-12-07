(** * r1 (2026-12-02): equality of programs on Nat, by a program.
    semantic_equal compares two programs of Nat -> Nat:
      1. syntactic equality, after normalising by combinator laws;
      2. induction by uniqueness of recursion: if g is rec[u,s], then
         f = g follows from  f 0 = u  (by evaluation) and
         f o succ = S s f    (a recursive call; no variables).
    rec[u,s] = S (S (S (K natrec) (K u)) (K s)) I behaves as natrec u s on
    every argument, but is a small value in which u and s are visible.
    Soundness, in partial correctness: if semantic_equal f g = true then
    whenever g n returns w, so does f n, for every numeral n. *)
From Stdlib Require Import String List Bool Arith Lia.
From BigStep Require Import tree typing soundness booleans department.
From Meta Require m19.

(** ** Combinator lemmas *)
Lemma S2_fwd : forall g h a p q w, g @ a ==> p -> h @ a ==> q -> p @ q ==> w -> 'S2[g, h] @ a ==> w.
Proof. intros. apply eval_s. eapply eval_pair; eassumption. Qed.
Lemma S2_inv : forall g h a w, 'S2[g, h] @ a ==> w -> exists p q, g @ a ==> p /\ h @ a ==> q /\ p @ q ==> w.
Proof.
  intros g h a w H. destruct (eval_evaln _ _ H) as [k Hk].
  destruct (evaln_S2_inv _ _ _ _ _ Hk) as [j [p [q [_ [Hp [Hq Hpq]]]]]].
  apply evaln_eval in Hp; apply evaln_eval in Hq; apply evaln_eval in Hpq. exists p, q. auto.
Qed.
Ltac det H1 H2 := pose proof (eval_deterministic _ _ H1 _ H2) as ->.

(** ** The recursion form *)
Definition rec (u s : Combination) : Combination := 'S2['S2['S2['K1 m19.natrec, 'K1 u], 'K1 s], 'I].

Lemma rec_inv : forall u s x w, rec u s @ x ==> w -> m19.natrec @ u @r s @r x ==> w.
Proof.
  intros u s x w H. unfold rec in H.
  destruct (S2_inv _ _ _ _ H) as [p [q [Hp [Hq Hpq]]]]. det Hq (I_eval x).
  destruct (S2_inv _ _ _ _ Hp) as [p1 [p2 [Hp1 [Hp2 Hp12]]]]. det Hp2 (eval_k s x).
  destruct (S2_inv _ _ _ _ Hp1) as [n1 [n2 [Hn1 [Hn2 Hn12]]]]. det Hn1 (eval_k m19.natrec x). det Hn2 (eval_k u x).
  eapply eval_appl; [eapply eval_appl; [exact Hn12|exact Hp12]|exact Hpq].
Qed.

(** ** Normalisation by combinator laws, at the top *)
(** Structural equality of trees; lazy, so a difference stops the comparison. *)
Fixpoint ceq (a b : Combination) : bool :=
  match a, b with
  | Lf, Lf => true
  | Sm a, Sm b => ceq a b
  | Fk a1 a2, Fk b1 b2 => if ceq a1 b1 then ceq a2 b2 else false
  | _, _ => false
  end.
Lemma ceq_iff : forall a b, ceq a b = true <-> a = b.
Proof.
  induction a as [|a IH|a1 IH1 a2 IH2]; intros [|b|b1 b2]; cbn; split; intros H; try discriminate; try congruence.
  - f_equal. apply IH, H.
  - injection H as <-. apply IH. reflexivity.
  - destruct (ceq a1 b1) eqn:E; [|discriminate]. apply IH1 in E. apply IH2 in H. congruence.
  - injection H as <- <-. rewrite (proj2 (IH1 a1) eq_refl). apply IH2. reflexivity.
Qed.
Lemma ceq_true : forall a b, ceq a b = true -> a = b.
Proof. intros a b. apply ceq_iff. Qed.
Lemma ceq_dec_eq : forall a b, ceq a b = if combination_eq_dec a b then true else false.
Proof.
  intros a b. destruct (combination_eq_dec a b) as [E|N]; [apply ceq_iff, E|].
  destruct (ceq a b) eqn:E; [apply ceq_true in E; contradiction|reflexivity].
Qed.

(** S (K a) I = a  and  S (K I) a = a, on every argument. *)
Definition norm (e : Combination) : Combination :=
  match e with
  | Fk (Sm (Fk Lf a)) i => if ceq i 'I then a else if ceq a 'I then i else e
  | _ => e
  end.

Lemma norm_iff : forall e x w, norm e @ x ==> w <-> e @ x ==> w.
Proof.
  intros e x w. destruct e as [|e0|e1 i]; try tauto.
  destruct e1 as [|e1'|]; try (cbn; tauto). destruct e1' as [| |l a]; try (cbn; tauto).
  destruct l; try (cbn; tauto). cbn [norm].
  destruct (ceq i 'I) eqn:E1; [apply ceq_true in E1; subst i|destruct (ceq a 'I) eqn:E2; [apply ceq_true in E2; subst a|tauto]].
  - split; intros H.
    + change (Fk (Sm (Fk Lf a)) 'I) with ('S2['K1 a, 'I]). eapply S2_fwd; [apply eval_k|apply I_eval|exact H].
    + destruct (S2_inv _ _ _ _ H) as [p [q [Hp [Hq Hpq]]]]. det Hp (eval_k a x). det Hq (I_eval x). exact Hpq.
  - split; intros H.
    + change (Fk (Sm (Fk Lf 'I)) i) with ('S2['K1 'I, i]). eapply S2_fwd; [apply eval_k|exact H|apply I_eval].
    + destruct (S2_inv _ _ _ _ H) as [p [q [Hp [Hq Hpq]]]]. det Hp (eval_k 'I x). det Hpq (I_eval q). exact Hq.
Qed.

(** ** Recognising rec[u,s] *)
Definition as_rec (b : Combination) : option (Combination * Combination) :=
  match b with
  | Fk (Sm (Fk (Sm (Fk (Sm (Fk Lf n)) (Fk Lf u))) (Fk Lf s))) i =>
      if ceq n m19.natrec && ceq i 'I then Some (u, s) else None
  | _ => None
  end.
Lemma as_rec_some : forall b u s, as_rec b = Some (u, s) -> b = rec u s.
Proof.
  intros b u s H. unfold as_rec in H.
  repeat match type of H with
  | context [match ?x with _ => _ end] => lazymatch type of x with Combination => destruct x; try discriminate end
  end.
  destruct (ceq _ m19.natrec) eqn:E1; [|discriminate]. destruct (ceq _ 'I) eqn:E2; [|discriminate].
  apply ceq_true in E1; apply ceq_true in E2. injection H as <- <-. subst. reflexivity.
Qed.

(** ** The prover *)
Definition base_okN (N : nat) (a u : Combination) : bool :=
  match runp N (a @ zero) with Some v => ceq v u | None => false end.
Lemma base_okN_sound : forall N a u, base_okN N a u = true -> a @ zero ==> u.
Proof.
  intros N a u H. unfold base_okN in H. destruct (runp N (a @ zero)) eqn:E; [|discriminate].
  apply ceq_true in H. subst. apply (runp_sound N). exact E.
Qed.
Definition base_ok : Combination -> Combination -> bool := base_okN 400.
Lemma base_ok_sound : forall a u, base_ok a u = true -> a @ zero ==> u.
Proof. exact (base_okN_sound 400). Qed.

Fixpoint semantic_equal (fuel : nat) (e1 e2 : Combination) : bool :=
  match fuel with
  | 0 => false
  | S n =>
      let a := norm e1 in let b := norm e2 in
      if ceq a b then true else
      match as_rec b with
      | Some (u, s) => base_ok a u && semantic_equal n ('S2['K1 a, m19.sucp]) ('S2[s, a])
      | None => false
      end
  end.

(** ** Soundness *)
Theorem semantic_equal_sound : forall fuel e1 e2, semantic_equal fuel e1 e2 = true ->
  forall k w, e2 @ numeral k ==> w -> e1 @ numeral k ==> w.
Proof.
  induction fuel as [|n IH]; intros e1 e2 H k w Hw; [discriminate|].
  cbn [semantic_equal] in H. apply (proj1 (norm_iff e1 _ _)). apply (proj2 (norm_iff e2 _ _)) in Hw.
  set (a := norm e1) in *. set (b := norm e2) in *. clearbody a b.
  destruct (ceq a b) eqn:Eab; [apply ceq_true in Eab; subst; exact Hw|].
  destruct (as_rec b) as [[u s]|] eqn:Eb; [|discriminate].
  apply andb_true_iff in H as [Hbase Hstep]. apply as_rec_some in Eb. subst b.
  apply rec_inv in Hw. revert w Hw. induction k as [|k IHk]; intros w Hw.
  - cbn [numeral] in *. pose proof (m19.natrec_zero_inv _ _ _ Hw) as ->. apply base_ok_sound, Hbase.
  - cbn [numeral] in Hw |- *. destruct (m19.natrec_succ_inv _ _ _ _ Hw) as [acc [p [Hacc [Hp Hpw]]]].
    pose proof (IHk acc Hacc) as Ha.
    assert (Hr : 'S2[s, a] @ numeral k ==> w) by (eapply S2_fwd; eassumption).
    pose proof (IH _ _ Hstep k w Hr) as Hl.
    destruct (S2_inv _ _ _ _ Hl) as [p1 [q1 [Hp1 [Hq1 Hpq1]]]]. det Hp1 (eval_k a (numeral k)).
    det Hq1 (m19.sucp_eval (numeral k)). exact Hpq1.
Qed.

(** ** Example: x + 0 = x *)
(** With + recursive on its first argument, x + y = natrec y (K succ) x,
    so  \x. x + 0  is  rec[0, K succ]. *)
Definition plus0 : Combination := rec zero ('K1 m19.sucp).

Lemma plus0_check : semantic_equal 3 'I plus0 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem plus_zero : forall k w, plus0 @ numeral k ==> w -> w = numeral k.
Proof.
  intros k w H. pose proof (semantic_equal_sound 3 _ _ plus0_check k w H) as HI.
  exact (eval_deterministic _ _ HI _ (I_eval (numeral k))).
Qed.

(** A false claim is not proved: x + 0 = succ x. *)
Lemma plus0_not_succ : semantic_equal 3 m19.sucp plus0 = false.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions semantic_equal_sound.
Print Assumptions plus_zero.
