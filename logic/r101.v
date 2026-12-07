(** * r101 (2026-12-04): the checker revised.
    - indT, runs, EvJ and fuel are dropped (r98's rule 19 becomes an unused
      number, and rule 34 lies past the table); x + 0 is redefined with recN and proved by indN (r103).
    - Every conclusion must have valid sort codes (validJ, decidable); a valid
      sort has values, so agreement at it has content.
    - The rule table is data: one template per rule, instantiated with the
      parameters by instT.  This is the form the tree program (r102) runs:
      one interpreter for all rules instead of one program per rule.
    chkR' (relation) and chkS' (function, no fuel), both sound. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness booleans department.
From BigStep Require lists identifiers functions.
From Meta Require m19.
From Reflect Require Import r1 r92 r97 r98.
Open Scope string_scope.

Notation Lo := BigStep.functions.left_of.
Notation Ro := BigStep.functions.right_of.

(** ** Templates.  Fk (tg k) arg with k = 0 parameter (arg = tg i), 1 constant,
    2 fork, 3 stem, 4 left part, 5 right part. *)
Fixpoint nthP (i P : Combination) : Combination :=
  match i with Lf => Lo P | Sm j => nthP j (Ro P) | _ => Lf end.
Fixpoint instT (tm P : Combination) : Combination :=
  match tm with
  | Fk Lf i => nthP i P
  | Fk (Sm Lf) c => c
  | Fk (Sm (Sm Lf)) (Fk a b) => Fk (instT a P) (instT b P)
  | Fk (Sm (Sm (Sm Lf))) a => Sm (instT a P)
  | Fk (Sm (Sm (Sm (Sm Lf)))) a => Lo (instT a P)
  | Fk (Sm (Sm (Sm (Sm (Sm Lf))))) a => Ro (instT a P)
  | _ => Lf
  end.
Definition tV (i : nat) : Combination := Fk (tg 0) (tg i).
Definition tC (c : Combination) : Combination := Fk (tg 1) c.
Definition tFK (a b : Combination) : Combination := Fk (tg 2) (Fk a b).
Definition tSM (a : Combination) : Combination := Fk (tg 3) a.
Definition tLO (a : Combination) : Combination := Fk (tg 4) a.
Definition tRO (a : Combination) : Combination := Fk (tg 5) a.

Definition tEq s f g := tFK (tC Lf) (tFK s (tFK f g)).
Definition tTot s M s2 := tFK (tC (Sm Lf)) (tFK s (tFK M s2)).
Definition tRJ p1 p2 J := tFK (tFK p1 p2) J.
Definition tS2 u v := tFK (tSM u) v.
Definition tK c := tFK (tC Lf) c.
Definition tcomp f g := tS2 (tK f) g.
Definition tpr f g := tS2 (tS2 (tK (tC 'pair)) f) g.
Definition tf3 X b h := tS2 (tS2 (tS2 (tK (tC X)) (tC 'I)) (tK b)) (tK h).
Definition tPair s t := tFK s t.
Definition tNP := tC Lf.
Definition x1 := tV 0. Definition x2 := tV 1. Definition x3 := tV 2. Definition x4 := tV 3. Definition x5 := tV 4.
Definition cN := tC sN. Definition cB := tC sB. Definition cU := tC sU.

Definition table : list Combination := [
  tRJ tNP tNP (tEq x1 x2 x2);
  tRJ (tEq x1 x2 x3) tNP (tEq x1 x3 x2);
  tRJ (tEq x1 x2 x3) (tEq x1 x3 x4) (tEq x1 x2 x4);
  tRJ (tEq x1 x2 x3) tNP (tEq x1 (tS2 x2 x4) (tS2 x3 x4));
  tRJ (tEq x1 x3 x4) tNP (tEq x1 (tS2 x2 x3) (tS2 x2 x4));
  tRJ (tEq x3 x4 x5) (tTot x1 x2 x3) (tEq x1 (tcomp x4 x2) (tcomp x5 x2));
  tRJ tNP tNP (tEq x1 (tcomp x2 (tC 'I)) x2);
  tRJ tNP tNP (tEq x1 (tcomp (tC 'I) x2) x2);
  tRJ tNP tNP (tEq x1 (tcomp (tcomp x2 x3) x4) (tcomp x2 (tcomp x3 x4)));
  tRJ tNP tNP (tEq x1 (tcomp (tS2 x2 x3) x4) (tS2 (tcomp x2 x4) (tcomp x3 x4)));
  tRJ (tTot x1 x4 x2) tNP (tEq x1 (tcomp (tK x3) x4) (tK x3));
  tRJ (tTot x1 x4 x2) tNP (tEq x1 (tcomp (tC 'fst) (tpr x3 x4)) x3);
  tRJ (tTot x1 x3 x2) tNP (tEq x1 (tcomp (tC 'snd) (tpr x3 x4)) x4);
  tRJ (tTot x1 x4 (tPair x2 x3)) tNP (tEq x1 (tpr (tcomp (tC 'fst) x4) (tcomp (tC 'snd) x4)) x4);
  tRJ (tTot x1 x2 cU) tNP (tEq x1 x2 (tK (tC Lf)));
  tRJ tNP tNP (tEq x1 (tcomp (tf3 RN x2 x3) (tC (at0 zero))) x2);
  tRJ tNP tNP (tEq (tPair cN x1) (tcomp (tf3 RN x2 x3) (tC stepNm)) (tcomp x3 (tpr (tC 'I) (tf3 RN x2 x3))));
  tRJ tNP tNP (tEq x1 (tcomp (tf3 BC x2 x3) (tC (at0 tt))) x2);
  tRJ tNP tNP (tEq x1 (tcomp (tf3 BC x2 x3) (tC (at0 ff))) x3);
  Lf;
  tRJ (tEq x1 (tcomp x2 (tC (at0 zero))) x3) (tEq (tPair cN x1) (tcomp x2 (tC stepNm)) (tcomp x4 (tpr (tC 'I) x2)))
      (tEq (tPair cN x1) x2 (tf3 RN x3 x4));
  tRJ (tEq x1 (tcomp x2 (tC (at0 tt))) x3) (tEq x1 (tcomp x2 (tC (at0 ff))) x4) (tEq (tPair cB x1) x2 (tf3 BC x3 x4));
  tRJ tNP tNP (tTot x1 (tC 'I) x1);
  tRJ tNP tNP (tTot (tPair x1 x2) (tC 'fst) x1);
  tRJ tNP tNP (tTot (tPair x1 x2) (tC 'snd) x2);
  tRJ (tTot x2 x4 x3) (tTot x1 x5 x2) (tTot x1 (tcomp x4 x5) x3);
  tRJ (tTot x1 x4 x2) (tTot x1 x5 x3) (tTot x1 (tpr x4 x5) (tPair x2 x3));
  tRJ tNP tNP (tTot x1 (tK (tC zero)) cN);
  tRJ tNP tNP (tTot x1 (tK (tC tt)) cB);
  tRJ tNP tNP (tTot x1 (tK (tC ff)) cB);
  tRJ tNP tNP (tTot x1 (tK (tC Lf)) cU);
  tRJ tNP tNP (tTot cN (tC m19.sucp) cN);
  tRJ (tTot x1 x3 x2) (tTot (tPair (tPair cN x1) x2) x4 x2) (tTot (tPair cN x1) (tf3 RN x3 x4) x2);
  tRJ (tTot x1 x3 x2) (tTot x1 x4 x2) (tTot (tPair cB x1) (tf3 BC x3 x4) x2)].
Fixpoint tupL (xs : list Combination) : Combination := match xs with [] => Lf | x :: ys => Fk x (tupL ys) end.
Definition tableT : Combination := tupL table.

Definition ruleN' (n : nat) (P : Combination) : Combination :=
  match n with
  | 19 | 34 => Lf
  | _ => ruleN n (Lo P) (Lo (Ro P)) (Lo (Ro (Ro P))) (Lo (Ro (Ro (Ro P)))) (Lo (Ro (Ro (Ro (Ro P)))))
  end.

Lemma nthP_Lf : forall i, nthP i Lf = Lf.
Proof. induction i as [|i IH|]; cbn; auto. Qed.
Lemma nthP_tag_none : forall t P, tagN t = None -> nthP t P = Lf.
Proof.
  induction t as [|t IH|]; intros P H; cbn in *; [discriminate| |reflexivity].
  destruct (tagN t); [discriminate|]. apply IH. reflexivity.
Qed.
Lemma tagN_tg : forall t n, tagN t = Some n -> t = tg n.
Proof.
  induction t as [|t IH|]; intros n H; cbn in H; [injection H as <-; reflexivity| |discriminate].
  destruct (tagN t) as [m|] eqn:E; [|discriminate]. injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

Lemma nthP_tg_S : forall k P, nthP (tg (S k)) P = nthP (tg k) (Ro P).
Proof. reflexivity. Qed.

Theorem table_spec : forall n P, instT (nthP (tg n) tableT) P = ruleN' n P.
Proof.
  intros n P. destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]; try reflexivity.
  unfold tableT, table, tupL. rewrite !nthP_tg_S. cbn [Ro]. rewrite nthP_Lf. reflexivity.
Qed.

(** ** Valid sorts *)
Fixpoint validS (s : Combination) : bool :=
  match s with
  | Lf | Sm Lf | Sm (Sm (Sm Lf)) => true
  | Fk a b => validS a && validS b
  | _ => false
  end.
Definition validJ (J : Combination) : bool :=
  match J with
  | Fk Lf (Fk s (Fk _ _)) => validS s
  | Fk (Sm Lf) (Fk s (Fk _ s2)) => validS s && validS s2
  | _ => false
  end.

Theorem validS_inhabited : forall s, validS s = true -> exists a, vals s a.
Proof.
  induction s as [|[|[|[|u|]|]|]|a IHa b IHb]; cbn; intro H; try discriminate.
  - exists zero. exists 0. reflexivity.
  - exists tt. left. reflexivity.
  - exists Lf. reflexivity.
  - apply andb_true_iff in H as [Ha Hb]. destruct (IHa Ha) as [x Hx]. destruct (IHb Hb) as [y Hy].
    exists (x '* y), x, y. auto.
Qed.
(** Agreement at a valid sort has content: there is a value at which f and g agree. *)
Theorem agreement_has_content : forall s f g, validS s = true -> agreeS s f g ->
  exists a, vals s a /\ forall w, f @ a ==> w <-> g @ a ==> w.
Proof. intros s f g Hv H. destruct (validS_inhabited s Hv) as [a Ha]. exists a. split; [exact Ha|apply H, Ha]. Qed.

(** ** Rules with valid conclusions *)
Definition ruleV (t P : Combination) : Combination :=
  let R := instT (nthP t tableT) P in if validJ (Ro R) then R else Lf.

Theorem ruleV_sound : forall t P p1 p2 J, ruleV t P = RJ p1 p2 J ->
  holdsJ p1 -> holdsJ p2 -> holdsJ J /\ validJ J = true.
Proof.
  intros t P p1 p2 J H. unfold ruleV in H.
  destruct (validJ (Ro (instT (nthP t tableT) P))) eqn:V; [|discriminate].
  rewrite H in V. cbn [Ro RJ] in V.
  destruct (tagN t) as [n|] eqn:E.
  - apply tagN_tg in E. subst t. rewrite table_spec in H. unfold ruleN' in H.
    intros H1 H2. split; [|exact V].
    destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
      try (exact (ruleN_sound _ _ _ _ _ _ _ _ _ H H1 H2)); discriminate.
  - rewrite (nthP_tag_none _ _ E) in H. discriminate.
Qed.

(** ** The checker *)
Inductive chkR' : Combination -> Combination -> Prop :=
| c'_triv : forall c, chkR' c Lf
| c'_rule : forall t P c1 c2 p1 p2 J, ruleV t P = RJ p1 p2 J -> chkR' c1 p1 -> chkR' c2 p2 ->
    chkR' (Fk (Sm t) (Fk P (Fk c1 c2))) J.

Theorem chkR'_sound : forall c J, chkR' c J -> J = Lf \/ (holdsJ J /\ validJ J = true).
Proof.
  intros c J H. induction H; [left; reflexivity|right].
  assert (K1 : holdsJ p1) by (destruct IHchkR'1 as [->|[K _]]; [exact I|exact K]).
  assert (K2 : holdsJ p2) by (destruct IHchkR'2 as [->|[K _]]; [exact I|exact K]).
  exact (ruleV_sound _ _ _ _ _ H K1 K2).
Qed.

Fixpoint chkS' (c : Combination) : Combination :=
  match c with
  | Fk (Sm t) (Fk P (Fk c1 c2)) =>
      match ruleV t P with
      | Fk (Fk p1 p2) J => if premOK p1 (chkS' c1) && premOK p2 (chkS' c2) then J else Lf
      | _ => Lf
      end
  | _ => Lf
  end.

Lemma premOK_chkR' : forall p c r, premOK p r = true -> chkR' c r -> chkR' c p.
Proof.
  intros p c r H Hr. destruct p as [|u|u v]; [apply c'_triv| |];
  cbn [premOK] in H; apply ceq_true in H; subst; exact Hr.
Qed.

Theorem chkS'_chkR' : forall c, chkR' c (chkS' c).
Proof.
  fix IH 1. intros c.
  destruct c as [| |t b]; [apply c'_triv|apply c'_triv|].
  destruct t as [|t|t1 t2]; [apply c'_triv| |apply c'_triv].
  destruct b as [| |P cs]; [apply c'_triv|apply c'_triv|].
  destruct cs as [| |c1 c2]; [apply c'_triv|apply c'_triv|]. cbn [chkS'].
  destruct (ruleV t P) as [| |[| |p1 p2] J] eqn:E; try apply c'_triv.
  destruct (premOK p1 (chkS' c1)) eqn:E1; [|apply c'_triv].
  destruct (premOK p2 (chkS' c2)) eqn:E2; [|apply c'_triv]. cbn [andb].
  eapply c'_rule; [exact E|eapply premOK_chkR'; [exact E1|apply IH]|eapply premOK_chkR'; [exact E2|apply IH]].
Qed.

Corollary chkS'_agree : forall c s f g, chkS' c = EqJ s f g -> agreeS s f g /\ validS s = true.
Proof.
  intros c s f g H. destruct (chkR'_sound _ _ (chkS'_chkR' c)) as [E|[K V]]; rewrite H in *; [discriminate|].
  exact (conj K V).
Qed.
Corollary chkS'_tot : forall c s M s2, chkS' c = TotJ s M s2 -> totS s M s2.
Proof.
  intros c s M s2 H. destruct (chkR'_sound _ _ (chkS'_chkR' c)) as [E|[K V]]; rewrite H in *; [discriminate|exact K].
Qed.

Definition r101_results := (table_spec, validS_inhabited, agreement_has_content, ruleV_sound, chkR'_sound,
  chkS'_chkR', chkS'_agree, chkS'_tot).
Print Assumptions r101_results.
