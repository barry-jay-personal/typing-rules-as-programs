(** * r45 (2026-12-03): the tree logic of r42 with arities and induction.
    A statement Fk (Fk A B) N says that A and B agree at every list of
    natOf N numerals.  Certificates are Fk tag payload, the tag a numeral:
      0 refl     Fk A N                         A = A
      1 sym      C
      2 law      Fk A N                         one law step at the top of A
      3 trans    Fk C1 C2
      4 congT    Fk H (Fk Cs N)                 H T = H T', from the certificates Cs for T = T'
      5 congH    Fk C T                         H T = H' T, from C for H = H'
      6 ind      Fk (Fk Cb Cs) (Fk f (Fk G (Fk H ps)))
                 f = Rc G H (x, ps), from the base and step certificates,
                 when ps does not read the first argument. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree.
From Reflect Require Import r28 r42.

Definition tg (k : nat) : Combination := Nat.iter k Sm Lf.
Fixpoint isnumL (xs : list tr) : bool := match xs with [] => true | x :: xs => isnum x && isnumL xs end.
Definition UTn (n : nat) (A B : Combination) : Prop :=
  forall xs, length xs = n -> isnumL xs = true -> evT A xs = evT B xs.

Definition P0 : Combination := Sm (Sm Lf).
Fixpoint prsT (i k : nat) : Combination := match k with 0 => Lf | S k => Fk (Sm (Sm (tg i))) (prsT (S i) k) end.
Definition cpT (H T : Combination) : Combination := Fk (Fk H T) Lf.
Definition rcT (G H : Combination) : Combination := Fk (Fk G H) (Sm Lf).

(** Terms that do not read the first argument. *)
Fixpoint indT (t : Combination) : bool :=
  match t with
  | Lf => true
  | Sm Lf => false
  | Sm (Sm n) => match n with Sm _ => true | _ => false end
  | Fk (Fk H T) Lf => indTs T
  | Fk (Fk _ _) (Sm _) => false
  | _ => true
  end
with indTs (T : Combination) : bool := match T with Fk a T => indT a && indTs T | _ => true end.

Lemma indT_ev_n : forall n t, csz t <= n ->
  (indT t = true -> forall x y rest, evT t (x :: rest) = evT t (y :: rest)) /\
  (indTs t = true -> forall x y rest, evTs t (x :: rest) = evTs t (y :: rest)).
Proof.
  induction n as [|n IH]; intros t Hs; [destruct t; cbn in Hs; lia|].
  destruct t as [|u|a b]; split; intros E x y rest; cbn [indT indTs] in E; try reflexivity.
  - destruct u as [|[|m|m1 m2]|u1 u2]; try discriminate; try reflexivity.
  - destruct a as [|a1|H T]; try reflexivity. destruct b as [|w|b1 b2]; try discriminate; try reflexivity.
    rewrite !evT_cp. f_equal. apply (proj2 (IH T ltac:(cbn [csz] in Hs; lia))); exact E.
  - cbn [evTs]. apply andb_true_iff in E as [E1 E2].
    rewrite (proj1 (IH a ltac:(cbn [csz] in Hs; lia)) E1 x y rest), (proj2 (IH b ltac:(cbn [csz] in Hs; lia)) E2 x y rest).
    reflexivity.
Qed.
Lemma indTs_ev : forall T x y rest, indTs T = true -> evTs T (x :: rest) = evTs T (y :: rest).
Proof. intros T x y rest E. exact (proj2 (indT_ev_n (csz T) T (le_n _)) E x y rest). Qed.

Lemma tg_natOf : forall k, natOf (tg k) = k. Proof. induction k; cbn; auto. Qed.

Lemma prsT_ev : forall k i pre rest, length pre = i -> length rest = k -> evTs (prsT i k) (pre ++ rest) = rest.
Proof.
  induction k as [|k IH]; intros i pre rest Hp Hr; [destruct rest; [reflexivity|discriminate]|].
  destruct rest as [|r rest]; [discriminate|]. cbn [prsT evTs]. f_equal.
  - cbn [evT]. rewrite tg_natOf, app_nth2 by lia. replace (i - length pre) with 0 by lia. reflexivity.
  - replace (pre ++ r :: rest) with ((pre ++ [r]) ++ rest) by (rewrite <- app_assoc; reflexivity).
    apply IH; [rewrite length_app; cbn; lia|cbn in Hr; lia].
Qed.
Lemma prsT1_ev : forall k x rest, length rest = k -> evTs (prsT 1 k) (x :: rest) = rest.
Proof. intros k x rest H. exact (prsT_ev k 1 [x] rest eq_refl H). Qed.

(** Induction: uniqueness of recursion on the first argument, at numerals. *)
Lemma indN_tree_sound : forall k f G H ps, indTs ps = true ->
  UTn (S k) (cpT f (Fk Lf (prsT 1 k))) (cpT G ps) ->
  UTn (S k) (cpT f (Fk (cpT (Sm Lf) (Fk P0 Lf)) (prsT 1 k))) (cpT H (Fk P0 (Fk f ps))) ->
  UTn (S k) f (cpT (rcT G H) (Fk P0 ps)).
Proof.
  intros k f G H ps Hi Hb Hs xs L N. unfold cpT, rcT, P0 in *. destruct xs as [|v rs]; [discriminate|]. injection L as L.
  cbn [isnumL] in N. apply andb_true_iff in N as [Nv Nr].
  rewrite evT_cp. change (evTs (Fk P0 ps) (v :: rs)) with (v :: evTs ps (v :: rs)).
  change (evT f (v :: rs) = rvT G H (evTs ps (v :: rs)) v).
  rewrite (indTs_ev ps v Lv rs Hi). destruct (isnum_num v Nv) as [m ->]. clear Nv.
  induction m as [|m IH].
  - pose proof (Hb (Lv :: rs) ltac:(cbn; lia) ltac:(cbn; exact Nr)) as B.
    rewrite !evT_cp in B. cbn [evTs] in B. rewrite prsT1_ev in B by exact L. exact B.
  - pose proof (Hs (num m :: rs) ltac:(cbn; lia) ltac:(cbn; rewrite num_isnum; exact Nr)) as St.
    rewrite !evT_cp in St. cbn [evTs] in St. rewrite prsT1_ev in St by exact L.
    rewrite evT_cp in St. cbn [evTs evT hd natOf nth] in St.
    cbn [num]. change (evT f (Sv (num m) :: rs) = evT H (num m :: rvT G H (evTs ps (Lv :: rs)) (num m) :: evTs ps (Lv :: rs))).
    rewrite St, IH, (indTs_ev ps (num m) Lv rs Hi). reflexivity.
Qed.

Fixpoint prsTt (i K : Combination) : Combination := match K with Sm K' => Fk (Sm (Sm i)) (prsTt (Sm i) K') | _ => Lf end.
Lemma prsTt_prsT : forall K i, prsTt (tg i) K = prsT i (natOf K).
Proof. induction K as [|K' IH|a _ b _]; intros i; cbn; auto. f_equal. exact (IH (S i)). Qed.

Definition baseS (f G ps K : Combination) : Combination :=
  Fk (Fk (cpT f (Fk Lf (prsTt (tg 1) K))) (cpT G ps)) (Sm K).
Definition stepS (f H ps K : Combination) : Combination :=
  Fk (Fk (cpT f (Fk (cpT (Sm Lf) (Fk P0 Lf)) (prsTt (tg 1) K))) (cpT H (Fk P0 (Fk f ps)))) (Sm K).

Fixpoint chk2 (C : Combination) : option Combination :=
  match C with
  | Fk tag P =>
    match tag with
    | Lf => match P with Fk A N => Some (Fk (Fk A A) N) | _ => None end
    | Sm t1 =>
      match t1 with
      | Lf => match chk2 P with Some (Fk (Fk A B) N) => Some (Fk (Fk B A) N) | _ => None end
      | Sm t2 =>
        match t2 with
        | Lf => match P with Fk A N => match lawT A with Some B => Some (Fk (Fk A B) N) | None => None end | _ => None end
        | Sm t3 =>
          match t3 with
          | Lf =>
            match P with
            | Fk C1 C2 =>
              match chk2 C1 with
              | Some (Fk (Fk A B) N) =>
                match chk2 C2 with
                | Some (Fk (Fk B2 D) N2) => if ceqT (Fk B N) (Fk B2 N2) then Some (Fk (Fk A D) N) else None
                | _ => None end
              | _ => None end
            | _ => None end
          | Sm t4 =>
            match t4 with
            | Lf =>
              match P with
              | Fk H CN => match CN with
                           | Fk Cs N => match chks2 Cs N with Some (Fk T T2) => Some (Fk (Fk (cpT H T) (cpT H T2)) N) | _ => None end
                           | _ => None end
              | _ => None end
            | Sm t5 =>
              match t5 with
              | Lf =>
                match P with
                | Fk C1 T => match chk2 C1 with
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
                            match chk2 Cb with
                            | Some Sb =>
                              match Sb with
                              | Fk _ (Sm K) =>
                                match chk2 Cs with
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
                    | Fk C1 N2 => match chk2 C1 with
                                  | Some (Fk (Fk A B) N) => match N with Fk _ _ => Some (Fk (Fk A B) N2) | _ => None end
                                  | _ => None end
                    | _ => None end
                  | _ => None end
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
with chks2 (Cs N : Combination) : option Combination :=
  match Cs with
  | Lf => Some (Fk Lf Lf)
  | Fk C1 Cs1 =>
    match chk2 C1 with
    | Some (Fk (Fk A B) N1) =>
      match chks2 Cs1 N with
      | Some (Fk T T2) => if ceqT N1 N then Some (Fk (Fk A T) (Fk B T2)) else None
      | _ => None end
    | _ => None end
  | _ => None
  end.

Definition holdsN (N A B : Combination) : Prop := match N with Fk _ _ => UT A B | _ => UTn (natOf N) A B end.
Definition UTsn (n : nat) (T T2 : Combination) : Prop :=
  forall xs, length xs = n -> isnumL xs = true -> evTs T xs = evTs T2 xs.
Definition UTs_all (T T2 : Combination) : Prop := forall xs, evTs T xs = evTs T2 xs.
Definition holdsTs (N T T2 : Combination) : Prop := match N with Fk _ _ => UTs_all T T2 | _ => UTsn (natOf N) T T2 end.

Lemma hN_refl : forall N A, holdsN N A A. Proof. intros [| |] A; intros xs; try (intros; reflexivity). Qed.
Lemma hN_sym : forall N A B, holdsN N A B -> holdsN N B A.
Proof. intros [| |] A B H; cbn in *; intros xs; try (intros L Nm; symmetry; apply H; assumption); symmetry; apply H. Qed.
Lemma hN_trans : forall N A B D, holdsN N A B -> holdsN N B D -> holdsN N A D.
Proof. intros [| |] A B D H1 H2; cbn in *; intros xs; try (intros L Nm; rewrite (H1 xs L Nm); apply H2; assumption); rewrite (H1 xs); apply H2. Qed.
Lemma hN_law : forall N A B, lawT A = Some B -> holdsN N A B.
Proof. intros [| |] A B E; cbn; intros xs; try intros _ _; symmetry; exact (lawT_ev A B E xs). Qed.
Lemma hN_congT : forall N H T T2, holdsTs N T T2 -> holdsN N (cpT H T) (cpT H T2).
Proof. intros [| |] H T T2 U; cbn in *; unfold cpT; intros xs; try intros L Nm; rewrite !evT_cp; [rewrite (U xs L Nm)|rewrite (U xs L Nm)|rewrite (U xs)]; reflexivity. Qed.
Lemma hN_congH : forall a b H H2 T, holdsN (Fk a b) H H2 -> holdsN (Fk a b) (cpT H T) (cpT H2 T).
Proof. intros a b H H2 T U xs. cbn in U. unfold cpT. rewrite !evT_cp. apply U. Qed.
Lemma hN_weaken : forall a b N A B, holdsN (Fk a b) A B -> holdsN N A B.
Proof. intros a b [| |] A B U; cbn in *; intros xs; try intros _ _; apply U. Qed.
Lemma hTs_nil : forall N, holdsTs N Lf Lf. Proof. intros [| |]; cbn; intros xs; try intros _ _; reflexivity. Qed.
Lemma hTs_cons : forall N A B T T2, holdsN N A B -> holdsTs N T T2 -> holdsTs N (Fk A T) (Fk B T2).
Proof. intros [| |] A B T T2 U Us; cbn in *; intros xs; try intros L Nm; cbn [evTs];
  [rewrite (U xs L Nm), (Us xs L Nm)|rewrite (U xs L Nm), (Us xs L Nm)|rewrite (U xs), (Us xs)]; reflexivity. Qed.
Lemma hN_ind : forall K f G H ps, indTs ps = true ->
  holdsN (Sm K) (cpT f (Fk Lf (prsTt (tg 1) K))) (cpT G ps) ->
  holdsN (Sm K) (cpT f (Fk (cpT (Sm Lf) (Fk P0 Lf)) (prsTt (tg 1) K))) (cpT H (Fk P0 (Fk f ps))) ->
  holdsN (Sm K) f (cpT (rcT G H) (Fk P0 ps)).
Proof.
  intros K f G H ps Hi Hb Hs. cbn [holdsN natOf] in *. rewrite prsTt_prsT in Hb, Hs.
  exact (indN_tree_sound (natOf K) f G H ps Hi Hb Hs).
Qed.

Lemma chk2_sound_n : forall n C, csz C <= n ->
  (forall S, chk2 C = Some S -> exists A B N, S = Fk (Fk A B) N /\ holdsN N A B) /\
  (forall N S, chks2 C N = Some S -> exists T T2, S = Fk T T2 /\ holdsTs N T T2).
Proof.
  induction n as [|n IH]; intros C Hs; [destruct C; cbn in Hs; lia|].
  split; [intros S E|intros N0 S E]; destruct C as [|C0|C1 C2]; cbn [chk2 chks2] in E; try discriminate;
  repeat match type of E with
  | context [match ?x with _ => _ end] => let V := fresh "V" in destruct x eqn:V; try discriminate E
  | context [if ?x then _ else _] => let V := fresh "V" in destruct x eqn:V; try discriminate E
  end;
  injection E as <-;
  repeat match goal with
  | V : _ && _ = true |- _ => apply andb_true_iff in V as [? ?]
  | V : ceqT ?a ?b = true |- _ => apply ceqT_true in V; unfold baseS, stepS in V; first [injection V as; subst | subst]
  | V : chk2 ?D = Some _ |- _ =>
      let K := fresh "K" in let U := fresh "U" in
      destruct (proj1 (IH D ltac:(cbn [csz] in Hs; lia)) _ V) as [? [? [? [K U]]]]; injection K as; subst; clear V
  | V : chks2 ?D ?M = Some _ |- _ =>
      let K := fresh "K" in let U := fresh "U" in
      destruct (proj2 (IH D ltac:(cbn [csz] in Hs; lia)) _ _ V) as [? [? [K U]]]; injection K as; subst; clear V
  end.
  all: try (do 3 eexists; split; [reflexivity|]); try (do 2 eexists; split; [reflexivity|]).
  all: first [ apply hN_refl | apply hN_sym; assumption | apply hN_law; assumption
             | eapply hN_trans; eassumption | apply hN_congT; assumption | apply hN_congH; assumption
             | eapply hN_weaken; eassumption | apply hN_ind; assumption
             | apply hTs_nil | apply hTs_cons; assumption ].
Qed.

Theorem chk2_sound : forall C A B N, chk2 C = Some (Fk (Fk A B) N) -> holdsN N A B.
Proof.
  intros C A B N E. destruct (proj1 (chk2_sound_n (csz C) C (le_n _)) _ E) as [A' [B' [N' [K U]]]].
  injection K as -> -> ->. exact U.
Qed.

(** ** A certificate for x + 0 = x, by induction *)
Definition cRefl (A N : Combination) := Fk (tg 0) (Fk A N).
Definition cSym (C : Combination) := Fk (tg 1) C.
Definition cLaw (A N : Combination) := Fk (tg 2) (Fk A N).
Definition cTrans (C1 C2 : Combination) := Fk (tg 3) (Fk C1 C2).
Definition cCongT (H Cs N : Combination) := Fk (tg 4) (Fk H (Fk Cs N)).
Definition cInd (Cb Cs f G H ps : Combination) := Fk (tg 6) (Fk (Fk Cb Cs) (Fk f (Fk G (Fk H ps)))).

Definition N1 : Combination := Sm Lf.
Definition Pr1 : Combination := Sm (Sm (Sm Lf)).
Definition Hs : Combination := cpT (Sm Lf) (Fk Pr1 Lf).
Definition addR : Combination := rcT P0 Hs.
Definition psZ : Combination := Fk Lf Lf.
Definition S0 : Combination := cpT (Sm Lf) (Fk P0 Lf).
Definition Tst : Combination := Fk P0 (Fk P0 psZ).
Definition c_base := cRefl (cpT P0 (Fk Lf Lf)) N1.
Definition c_step :=
  cTrans (cLaw (cpT P0 (Fk S0 Lf)) N1)
         (cSym (cTrans (cLaw (cpT Hs Tst) N1)
                       (cCongT (Sm Lf) (Fk (cLaw (cpT Pr1 Tst) N1) Lf) N1))).
Definition c_xplus0 := cSym (cInd c_base c_step P0 P0 Hs psZ).
Lemma c_xplus0_ok : chk2 c_xplus0 = Some (Fk (Fk (cpT addR (Fk P0 psZ)) P0) N1). Proof. vm_compute. reflexivity. Qed.

(** Read on numbers: x + 0 = x. *)
Theorem xplus0_by_tree_certificate : holdsN N1 (cpT addR (Fk P0 psZ)) P0.
Proof. exact (chk2_sound _ _ _ _ c_xplus0_ok). Qed.
