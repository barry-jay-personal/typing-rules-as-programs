(** * r48 (2026-12-03): a lemma rule for the tree logic of r45.
    Tag 8, instance:  Fk C (Fk T M).  If C proves A = B at the numeral
    arity N, and T is a tuple of exactly natOf N terms, then
    A T = B T at every numeral arity M.  Sound because every term maps
    numerals to numerals.  Lemmas proved by induction hold only at
    numerals, so congH (which needs all trees) cannot use them; this rule
    can.  Example: commutativity of addition, from x + 0 = x and
    x + S y = S (x + y). *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree.
From Reflect Require Import r28 r42 r45.

Fixpoint lenT (T N : Combination) : bool :=
  match T with
  | Lf => match N with Lf => true | _ => false end
  | Fk _ T2 => match N with Sm N2 => lenT T2 N2 | _ => false end
  | Sm _ => false
  end.

(** ** Every term maps numerals to numerals. *)
Lemma isnumL_hd : forall xs, isnumL xs = true -> isnum (hd Lv xs) = true.
Proof. intros [|x xs] H; cbn in *; auto. apply andb_true_iff in H as [H _]; exact H. Qed.
Lemma isnumL_tl : forall xs, isnumL xs = true -> isnumL (tl xs) = true.
Proof. intros [|x xs] H; cbn in *; auto. apply andb_true_iff in H as [_ H]; exact H. Qed.
Lemma isnumL_nth : forall k xs, isnumL xs = true -> isnum (nth k xs Lv) = true.
Proof. induction k; intros [|x xs] H; cbn in *; auto; apply andb_true_iff in H as [H1 H2]; auto. Qed.

Lemma evT_num_n : forall n t, csz t <= n -> forall xs, isnumL xs = true ->
  isnum (evT t xs) = true /\ isnumL (evTs t xs) = true.
Proof.
  induction n as [|n IH]; intros t Hs xs Hx; [destruct t; cbn in Hs; lia|].
  destruct t as [|u|a b]; cbn [csz] in Hs.
  - split; reflexivity.
  - split; [|reflexivity]. destruct u as [|[|m|m1 m2]|u1 u2]; cbn [evT]; auto;
      first [apply isnumL_nth, Hx | cbn [isnum]; apply isnumL_hd, Hx].
  - split.
    + destruct a as [|a1|H T]; [reflexivity|reflexivity|].
      destruct b as [|w|b1 b2]; [| |reflexivity].
      * rewrite evT_cp. cbn [csz] in Hs.
        apply (proj1 (IH H ltac:(lia) _ (proj2 (IH T ltac:(lia) xs Hx)))).
      * change (isnum (rvT H T (tl xs) (hd Lv xs)) = true). cbn [csz] in Hs.
        destruct (isnum_num _ (isnumL_hd xs Hx)) as [m ->]. pose proof (isnumL_tl xs Hx) as Ht.
        induction m as [|m IHm]; cbn [num rvT].
        -- exact (proj1 (IH H ltac:(lia) _ Ht)).
        -- refine (proj1 (IH T ltac:(lia) _ _)). cbn [isnumL]. rewrite num_isnum, IHm, Ht. reflexivity.
    + cbn [evTs isnumL]. cbn [csz] in Hs. rewrite (proj1 (IH a ltac:(lia) xs Hx)), (proj2 (IH b ltac:(lia) xs Hx)). reflexivity.
Qed.

Lemma lenT_evTs : forall T N xs, lenT T N = true -> length (evTs T xs) = natOf N.
Proof. induction T as [| |t _ T IH]; intros [|N|] xs E; cbn in *; try discriminate; auto. Qed.

Lemma hN_inst : forall N M A B T, lenT T N = true ->
  match N with Fk _ _ => False | _ => True end -> match M with Fk _ _ => False | _ => True end ->
  holdsN N A B -> holdsN M (cpT A T) (cpT B T).
Proof.
  intros N M A B T E HN HM U.
  assert (U' : UTn (natOf N) A B) by (destruct N; [exact U|exact U|contradiction]).
  assert (G : UTn (natOf M) (cpT A T) (cpT B T)).
  { intros xs L Nx. unfold cpT. rewrite !evT_cp. apply U'.
    - apply lenT_evTs, E.
    - exact (proj2 (evT_num_n (csz T) T (le_n _) xs Nx)). }
  destruct M; [exact G|exact G|contradiction].
Qed.

Fixpoint chk3 (C : Combination) : option Combination :=
  match C with
  | Fk tag P =>
    match tag with
    | Lf => match P with Fk A N => Some (Fk (Fk A A) N) | _ => None end
    | Sm t1 =>
      match t1 with
      | Lf => match chk3 P with Some (Fk (Fk A B) N) => Some (Fk (Fk B A) N) | _ => None end
      | Sm t2 =>
        match t2 with
        | Lf => match P with Fk A N => match lawT A with Some B => Some (Fk (Fk A B) N) | None => None end | _ => None end
        | Sm t3 =>
          match t3 with
          | Lf =>
            match P with
            | Fk C1 C2 =>
              match chk3 C1 with
              | Some (Fk (Fk A B) N) =>
                match chk3 C2 with
                | Some (Fk (Fk B2 D) N2) => if ceqT (Fk B N) (Fk B2 N2) then Some (Fk (Fk A D) N) else None
                | _ => None end
              | _ => None end
            | _ => None end
          | Sm t4 =>
            match t4 with
            | Lf =>
              match P with
              | Fk H CN => match CN with
                           | Fk Cs N => match chks3 Cs N with Some (Fk T T2) => Some (Fk (Fk (cpT H T) (cpT H T2)) N) | _ => None end
                           | _ => None end
              | _ => None end
            | Sm t5 =>
              match t5 with
              | Lf =>
                match P with
                | Fk C1 T => match chk3 C1 with
                             | Some (Fk (Fk H H2) N) => match N with Fk _ _ => Some (Fk (Fk (cpT H T) (cpT H2 T)) N) | _ => None end
                             | _ => None end
                | _ => None end
              | Sm t6 =>
                match t6 with
                | Lf =>
                  match P with
                  | Fk CC FGHp =>
                    match CC with
                    | Fk Cb Cs =>
                      match FGHp with
                      | Fk f GHp =>
                        match GHp with
                        | Fk G Hp =>
                          match Hp with
                          | Fk H ps =>
                            match chk3 Cb with
                            | Some Sb =>
                              match Sb with
                              | Fk _ (Sm K) =>
                                match chk3 Cs with
                                | Some Ss =>
                                  if indTs ps && ceqT Sb (baseS f G ps K) && ceqT Ss (stepS f H ps K)
                                  then Some (Fk (Fk f (cpT (rcT G H) (Fk P0 ps))) (Sm K)) else None
                                | None => None end
                              | _ => None end
                            | None => None end
                          | _ => None end
                        | _ => None end
                      | _ => None end
                    | _ => None end
                  | _ => None end
                | Sm t7 =>
                  match t7 with
                  | Lf =>
                    match P with
                    | Fk C1 N2 => match chk3 C1 with
                                  | Some (Fk (Fk A B) N) => match N with Fk _ _ => Some (Fk (Fk A B) N2) | _ => None end
                                  | _ => None end
                    | _ => None end
                  | Sm t8 =>
                    match t8 with
                    | Lf =>
                      match P with
                      | Fk C1 TM =>
                        match TM with
                        | Fk T M =>
                          match chk3 C1 with
                          | Some (Fk (Fk A B) N) =>
                            match N with
                            | Fk _ _ => None
                            | _ => match M with
                                   | Fk _ _ => None
                                   | _ => if lenT T N then Some (Fk (Fk (cpT A T) (cpT B T)) M) else None end
                            end
                          | _ => None end
                        | _ => None end
                      | _ => None end
                    | _ => None end
                  | Fk _ _ => None end
                | _ => None end
              | _ => None end
            | _ => None end
          | _ => None end
        | _ => None end
      | _ => None end
    | Fk _ _ => None
    end
  | _ => None
  end
with chks3 (Cs N : Combination) : option Combination :=
  match Cs with
  | Lf => Some (Fk Lf Lf)
  | Fk C1 Cs1 =>
    match chk3 C1 with
    | Some (Fk (Fk A B) N1) =>
      match chks3 Cs1 N with
      | Some (Fk T T2) => if ceqT N1 N then Some (Fk (Fk A T) (Fk B T2)) else None
      | _ => None end
    | _ => None end
  | _ => None
  end.


Lemma chk3_sound_n : forall n C, csz C <= n ->
  (forall S, chk3 C = Some S -> exists A B N, S = Fk (Fk A B) N /\ holdsN N A B) /\
  (forall N S, chks3 C N = Some S -> exists T T2, S = Fk T T2 /\ holdsTs N T T2).
Proof.
  induction n as [|n IH]; intros C Hs; [destruct C; cbn in Hs; lia|].
  split; [intros S E|intros N0 S E]; destruct C as [|C0|C1 C2]; cbn [chk3 chks3] in E; try discriminate;
  repeat match type of E with
  | context [match ?x with _ => _ end] => let V := fresh "V" in destruct x eqn:V; try discriminate E
  | context [if ?x then _ else _] => let V := fresh "V" in destruct x eqn:V; try discriminate E
  end;
  injection E as <-;
  repeat match goal with
  | V : _ && _ = true |- _ => apply andb_true_iff in V as [? ?]
  | V : ceqT ?a ?b = true |- _ => apply ceqT_true in V; unfold baseS, stepS in V; first [injection V as; subst | subst]
  | V : chk3 ?D = Some _ |- _ =>
      let K := fresh "K" in let U := fresh "U" in
      destruct (proj1 (IH D ltac:(cbn [csz] in Hs; lia)) _ V) as [? [? [? [K U]]]]; injection K as; subst; clear V
  | V : chks3 ?D ?M = Some _ |- _ =>
      let K := fresh "K" in let U := fresh "U" in
      destruct (proj2 (IH D ltac:(cbn [csz] in Hs; lia)) _ _ V) as [? [? [K U]]]; injection K as; subst; clear V
  end.
  all: try (do 3 eexists; split; [reflexivity|]); try (do 2 eexists; split; [reflexivity|]).
  all: first [ apply hN_refl | apply hN_sym; assumption | apply hN_law; assumption
             | eapply hN_trans; eassumption | apply hN_congT; assumption | apply hN_congH; assumption
             | eapply hN_weaken; eassumption | apply hN_ind; assumption
             | eapply hN_inst; [eassumption|exact I|exact I|eassumption]
             | apply hTs_nil | apply hTs_cons; assumption ].
Qed.

Theorem chk3_sound : forall C A B N, chk3 C = Some (Fk (Fk A B) N) -> holdsN N A B.
Proof.
  intros C A B N E. destruct (proj1 (chk3_sound_n (csz C) C (le_n _)) _ E) as [A' [B' [N' [K U]]]].
  injection K as -> -> ->. exact U.
Qed.
Print Assumptions chk3_sound.

(** ** Building certificates (untrusted: whatever is built is checked). *)
Definition NA : Combination := Fk Lf Lf.
Definition N2 : Combination := Sm (Sm Lf).
Definition cCongH (C T : Combination) := Fk (tg 5) (Fk C T).
Definition cWeak (C N : Combination) := Fk (tg 7) (Fk C N).
Definition cInst (C T M : Combination) := Fk (tg 8) (Fk C (Fk T M)).

(** nrm k A = (A', C) with C proving A = A' at all trees: normalise the head
    and the tuple, then take a law step at the top and repeat. *)
Fixpoint nrm (k : nat) (A : Combination) : Combination * Combination :=
  match k with
  | 0 => (A, cRefl A NA)
  | S k =>
    match A with
    | Fk (Fk H T) Lf =>
      let fix nrms (T : Combination) : Combination * Combination :=
        match T with
        | Fk t T2 => let (t', c) := nrm k t in let (T', cs) := nrms T2 in (Fk t' T', Fk c cs)
        | _ => (T, Lf)
        end in
      let (H', cH) := nrm k H in
      let (T', cTs) := nrms T in
      let A1 := cpT H' T' in
      let c1 := cTrans (cCongH cH T) (cCongT H' cTs NA) in
      match lawT A1 with
      | Some B => let (B', cB) := nrm k B in (B', cTrans c1 (cTrans (cLaw A1 NA) cB))
      | None => (A1, c1)
      end
    | _ => (A, cRefl A NA)
    end
  end.

Definition fuel := 40.
(** A = B at arity N, when both have the same normal form. *)
Definition joinC (A B N : Combination) : Combination :=
  let (A', cA) := nrm fuel A in let (B', cB) := nrm fuel B in cTrans (cWeak cA N) (cSym (cWeak cB N)).
(** A = B at arity N, through the equation L = R that C proves at N. *)
Definition viaC (A B N C : Combination) : Combination :=
  match chk3 C with
  | Some (Fk (Fk L R) _) => cTrans (joinC A L N) (cTrans C (joinC R B N))
  | _ => Lf
  end.

(** ** x + S y = S (x + y): both sides equal the same recursion. *)
Definition SPr1 : Combination := cpT (Sm Lf) (Fk Pr1 Lf).
Definition SP0 : Combination := cpT (Sm Lf) (Fk P0 Lf).
Definition ps1 : Combination := Fk Pr1 Lf.
Definition f2 : Combination := cpT addR (Fk P0 (Fk SPr1 Lf)).
Definition g2 : Combination := cpT (Sm Lf) (Fk (cpT addR (Fk P0 ps1)) Lf).
Definition indC (f G H ps K : Combination) : Combination :=
  cInd (joinC (cpT f (Fk Lf (prsTt (tg 1) K))) (cpT G ps) (Sm K))
       (joinC (cpT f (Fk (cpT (Sm Lf) (Fk P0 Lf)) (prsTt (tg 1) K))) (cpT H (Fk P0 (Fk f ps))) (Sm K))
       f G H ps.
Definition c_plusS : Combination := cTrans (indC f2 SP0 Hs ps1 (Sm Lf)) (cSym (indC g2 SP0 Hs ps1 (Sm Lf))).
Lemma c_plusS_ok : chk3 c_plusS = Some (Fk (Fk f2 g2) N2). Proof. vm_compute. reflexivity. Qed.

(** ** y + x = x + y, by induction on x, with both lemmas as instances. *)
Definition fC : Combination := cpT addR (Fk Pr1 (Fk P0 Lf)).
Definition c_base3 : Combination :=
  viaC (cpT fC (Fk Lf ps1)) (cpT P0 ps1) N2 (cInst c_xplus0 ps1 N2).
Definition c_step3 : Combination :=
  viaC (cpT fC (Fk SP0 ps1)) (cpT Hs (Fk P0 (Fk fC ps1))) N2 (cInst c_plusS (Fk Pr1 (Fk P0 Lf)) N2).
Definition c_comm : Combination := cInd c_base3 c_step3 fC P0 Hs ps1.
Lemma c_comm_ok : chk3 c_comm = Some (Fk (Fk fC (cpT addR (Fk P0 ps1))) N2). Proof. vm_compute. reflexivity. Qed.

(** Read on numbers: y + x = x + y. *)
Theorem comm_by_tree_certificate : holdsN N2 (cpT addR (Fk Pr1 (Fk P0 Lf))) (cpT addR (Fk P0 (Fk Pr1 Lf))).
Proof. exact (chk3_sound _ _ _ _ c_comm_ok). Qed.
Print Assumptions comm_by_tree_certificate.
