(** * r73 (2026-12-04): booleans in the tree logic.
    The list logic of r59 gains a third sort SB, of booleans, with values of
    their own.  Values are trees (r28's tr): a number is a stem spine, a list
    a right spine of forks whose left branches are numbers, and a boolean is
    a fork whose left branch is the fork Fv Lv Lv (so neither a number nor a
    list):
      ttV = Fv (Fv Lv Lv) Lv          ffV = Fv (Fv Lv Lv) (Sv Lv)
    Terms, read by [evB] at every argument list, are r59's terms and three more:
      Fk Lf (Sm _)            true  (canonically ttT = Fk Lf (Sm Lf))
      Fk Lf (Fk _ _)          false (canonically ffT = Fk Lf (Fk Lf Lf))
      Fk (Sm (Fk G H)) Lf     boolean recursion on the first argument:
                              tt -> G ps,  anything else -> H ps
    Laws: r59's, constants applied are constants, and the boolean recursion
    at the two constants.  Sorts are tagged in signatures by Lf (number),
    a stem (list) and a fork (boolean).  The checker chkB is r59's with
    rule 11, the boolean case: from certificates of f (tt, ys) = G ys and
    f (ff, ys) = H ys at a signature whose first sort is SB, conclude
    f = brec G H (x0, ps). *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree.
From Reflect Require Import r28 r42 r45 r48 r51 r53 r59.

(** ** Sorts and values *)
Inductive sort3 : Type := SN | SL | SB.
Definition sort3_beq (a b : sort3) : bool :=
  match a, b with SN, SN | SL, SL | SB, SB => true | _, _ => false end.
Lemma sort3_beq_eq : forall a b, sort3_beq a b = true -> a = b. Proof. intros [] []; cbn; congruence. Qed.

Definition ttV : tr := Fv (Fv Lv Lv) Lv.
Definition ffV : tr := Fv (Fv Lv Lv) (Sv Lv).
Definition isttV (v : tr) : bool := match v with Fv (Fv Lv Lv) Lv => true | _ => false end.
Definition isbool (v : tr) : bool :=
  match v with Fv (Fv Lv Lv) Lv => true | Fv (Fv Lv Lv) (Sv Lv) => true | _ => false end.
Lemma isbool_inv : forall v, isbool v = true -> v = ttV \/ v = ffV.
Proof.
  intros v H. unfold isbool in H.
  repeat match type of H with context [match ?x with Lv => _ | Sv _ => _ | Fv _ _ => _ end] => destruct x; try discriminate H end;
  auto.
Qed.
(** Booleans are neither numbers nor lists, and differ from each other. *)
Lemma bool_values_proper : isnum ttV = false /\ islst ttV = false /\ isnum ffV = false /\ islst ffV = false /\ ttV <> ffV.
Proof. repeat split; try reflexivity. discriminate. Qed.

Definition srtB (s : sort3) (v : tr) : Prop :=
  match s with SN => isnum v = true | SL => islst v = true | SB => isbool v = true end.
Definition sortedB (sig : list sort3) (xs : list tr) : Prop := Forall2 srtB sig xs.
Lemma sortedB_nth : forall sig xs i s, sortedB sig xs -> nth_error sig i = Some s -> srtB s (nth i xs Lv).
Proof.
  intros sig xs i s H; revert i; induction H as [|s0 x sig xs Hx H IH]; intros [|i] E; cbn in *; try discriminate.
  - injection E as <-. exact Hx.
  - apply IH, E.
Qed.

(** ** Terms *)
Definition ttT : Combination := Fk Lf (Sm Lf).
Definition ffT : Combination := Fk Lf (Fk Lf Lf).
Definition brecT (G H : Combination) : Combination := Fk (Sm (Fk G H)) Lf.

Fixpoint evB (A : Combination) (xs : list tr) {struct A} : tr :=
  match A with
  | Lf => Lv
  | Sm Lf => Sv (hd Lv xs)
  | Sm (Sm n) => nth (natOf n) xs Lv
  | Fk Lf (Sm _) => ttV
  | Fk Lf (Fk _ _) => ffV
  | Fk (Sm Lf) Lf => Fv (nth 0 xs Lv) (nth 1 xs Lv)
  | Fk (Sm (Fk G H)) Lf => if isttV (hd Lv xs) then evB G (tl xs) else evB H (tl xs)
  | Fk (Fk H T) Lf =>
      evB H ((fix evBs (T : Combination) : list tr := match T with Fk t T => evB t xs :: evBs T | _ => [] end) T)
  | Fk (Fk G H) (Sm _) =>
      (fix r (v : tr) : tr := match v with Sv u => evB H (u :: r u :: tl xs) | _ => evB G (tl xs) end) (hd Lv xs)
  | Fk (Fk G H) (Fk _ _) =>
      (fix r (v : tr) : tr := match v with Fv a b => evB H (a :: b :: r b :: tl xs) | _ => evB G (tl xs) end) (hd Lv xs)
  | _ => Lv
  end.
Fixpoint evBs (T : Combination) (xs : list tr) : list tr := match T with Fk t T => evB t xs :: evBs T xs | _ => [] end.

Lemma evB_cp : forall H T xs, evB (Fk (Fk H T) Lf) xs = evB H (evBs T xs).
Proof. intros H T xs. cbn [evB]. f_equal. induction T; cbn; auto. f_equal. exact IHT2. Qed.
Definition rvB (G H : Combination) (ps : list tr) : tr -> tr :=
  fix r (v : tr) : tr := match v with Sv u => evB H (u :: r u :: ps) | _ => evB G ps end.
Definition lvB (G H : Combination) (ps : list tr) : tr -> tr :=
  fix r (v : tr) : tr := match v with Fv a b => evB H (a :: b :: r b :: ps) | _ => evB G ps end.
Lemma evB_rc : forall G H w v ps, evB (Fk (Fk G H) (Sm w)) (v :: ps) = rvB G H ps v.
Proof. reflexivity. Qed.
Lemma evB_lc : forall G H a b v ps, evB (Fk (Fk G H) (Fk a b)) (v :: ps) = lvB G H ps v.
Proof. reflexivity. Qed.
Lemma evB_br : forall G H v ps, evB (brecT G H) (v :: ps) = if isttV v then evB G ps else evB H ps.
Proof. reflexivity. Qed.

Lemma nthT_evB : forall n T xs, evB (nthT n T) xs = nth (natOf n) (evBs T xs) Lv.
Proof. induction n; intros [| |t T] xs; cbn; auto. Qed.
Lemma mapcpT_evB : forall T0 T xs, evBs (mapcpT T0 T) xs = evBs T0 (evBs T xs).
Proof. induction T0; intros T xs; cbn [mapcpT evBs]; auto. rewrite evB_cp, IHT0_2. reflexivity. Qed.

Definition UB (A B : Combination) : Prop := forall xs, evB A xs = evB B xs.

(** ** Laws: r59's, constants applied, and the boolean recursion at the constants. *)
Lemma lawT_evB : forall A B, lawT A = Some B -> UB B A.
Proof.
  intros A B E xs. unfold lawT in E.
  repeat match type of E with
  | context [match ?x with Lf => _ | Sm _ => _ | Fk _ _ => _ end] => destruct x; try discriminate E
  end.
  all: injection E as <-.
  all: first [ rewrite !evB_cp, mapcpT_evB; reflexivity
             | rewrite evB_cp, nthT_evB; reflexivity
             | rewrite !evB_cp; reflexivity
             | repeat (first [rewrite evB_cp | progress cbn [evBs hd]]); rewrite !evB_rc; reflexivity ].
Qed.
Lemma lawLst_evB : forall A B, lawLst A = Some B -> UB B A.
Proof.
  intros A B E xs. unfold lawLst in E.
  repeat match type of E with
  | context [match ?x with Lf => _ | Sm _ => _ | Fk _ _ => _ end] => destruct x; try discriminate E
  end.
  all: injection E as <-; unfold cpT.
  all: repeat (first [rewrite evB_cp | progress cbn [evBs hd tl nth]]); rewrite ?evB_lc; reflexivity.
Qed.
Lemma lawNil_evB : forall A B, lawNil A = Some B -> UB B A.
Proof.
  intros A B E xs. unfold lawNil in E.
  repeat match type of E with
  | context [match ?x with Lf => _ | Sm _ => _ | Fk _ _ => _ end] => destruct x; try discriminate E
  end.
  injection E as <-. rewrite evB_cp. reflexivity.
Qed.
Lemma lawL_evB : forall A B, lawL A = Some B -> UB B A.
Proof.
  intros A B E. unfold lawL in E. destruct (lawNil A) eqn:E0.
  - injection E as <-. exact (lawNil_evB A c E0).
  - destruct (lawT A) eqn:E1.
    + injection E as <-. exact (lawT_evB A c E1).
    + exact (lawLst_evB A B E).
Qed.

Definition lawBool (A : Combination) : option Combination :=
  match A with
  | Fk A1 A2 =>
    match A2 with
    | Lf =>
      match A1 with
      | Fk Hd T =>
        match Hd with
        | Fk h1 h2 =>
          match h1 with
          | Lf => match h2 with Lf => None | Sm _ => Some Hd | Fk _ _ => Some Hd end
          | Sm h3 =>
            match h3 with
            | Fk G H =>
              match h2 with
              | Lf =>
                match T with
                | Fk t R =>
                  match t with
                  | Fk t1 t2 =>
                    match t1 with
                    | Lf => match t2 with Lf => None | Sm _ => Some (cpT G R) | Fk _ _ => Some (cpT H R) end
                    | _ => None end
                  | _ => None end
                | _ => None end
              | _ => None end
            | _ => None end
          | _ => None end
        | _ => None end
      | _ => None end
    | _ => None end
  | _ => None
  end.
Lemma lawBool_ev : forall A B, lawBool A = Some B -> UB B A.
Proof.
  intros A B E xs. unfold lawBool in E.
  repeat match type of E with
  | context [match ?x with Lf => _ | Sm _ => _ | Fk _ _ => _ end] => destruct x; try discriminate E
  end.
  all: injection E as <-; unfold cpT; rewrite !evB_cp; cbn [evBs evB hd tl isttV]; reflexivity.
Qed.

Definition lawLB (A : Combination) : option Combination :=
  match lawL A with Some B => Some B | None => lawBool A end.
Lemma lawLB_ev : forall A B, lawLB A = Some B -> UB B A.
Proof.
  intros A B E. unfold lawLB in E. destruct (lawL A) eqn:E0.
  - injection E as <-. exact (lawL_evB A c E0).
  - exact (lawBool_ev A B E).
Qed.

(** ** Sorts of terms *)
Fixpoint soB (sig : list sort3) (t : Combination) {struct t} : option sort3 :=
  match t with
  | Lf => Some SN
  | Sm Lf => match sig with SN :: _ => Some SN | _ => None end
  | Sm (Sm n) => nth_error sig (natOf n)
  | Fk Lf Lf => Some SL
  | Fk Lf (Sm _) => Some SB
  | Fk Lf (Fk _ _) => Some SB
  | Fk (Sm Lf) Lf => match sig with SN :: SL :: _ => Some SL | _ => None end
  | Fk (Sm (Fk G H)) Lf =>
      match sig with
      | SB :: ps =>
        match soB ps G with
        | Some R => match soB ps H with Some R' => if sort3_beq R R' then Some R else None | None => None end
        | None => None end
      | _ => None end
  | Fk (Fk H T) Lf => match soBs sig T with Some sg => soB sg H | None => None end
  | Fk (Fk G H) (Sm _) =>
      match sig with
      | SN :: ps =>
        match soB ps G with
        | Some R => match soB (SN :: R :: ps) H with Some R' => if sort3_beq R R' then Some R else None | None => None end
        | None => None end
      | _ => None end
  | Fk (Fk G H) (Fk _ _) =>
      match sig with
      | SL :: ps =>
        match soB ps G with
        | Some R => match soB (SN :: SL :: R :: ps) H with Some R' => if sort3_beq R R' then Some R else None | None => None end
        | None => None end
      | _ => None end
  | _ => None
  end
with soBs (sig : list sort3) (T : Combination) {struct T} : option (list sort3) :=
  match T with
  | Lf => Some []
  | Fk t T => match soB sig t, soBs sig T with Some s, Some sg => Some (s :: sg) | _, _ => None end
  | _ => None
  end.

Lemma soB_ok_n : forall n t, csz t <= n ->
  (forall sig s xs, soB sig t = Some s -> sortedB sig xs -> srtB s (evB t xs)) /\
  (forall sig sg xs, soBs sig t = Some sg -> sortedB sig xs -> sortedB sg (evBs t xs)).
Proof.
  induction n as [|n IH]; intros t Hs; [destruct t; cbn in Hs; lia|].
  split.
  - intros sig s xs E H. destruct t as [|u|a b].
    + injection E as <-. reflexivity.
    + destruct u as [|m|u1 u2]; cbn [soB] in E; try discriminate.
      * destruct sig as [|[| |] sig]; try discriminate. injection E as <-.
        inversion H; subst. cbn. assumption.
      * exact (sortedB_nth sig xs _ s H E).
    + cbn [csz] in Hs. destruct a as [|a1|H0 T].
      * destruct b; cbn [soB] in E; try discriminate; injection E as <-; reflexivity.
      * destruct a1 as [|a2|G0 H0]; destruct b; cbn [soB] in E; try discriminate.
        -- destruct sig as [|[| |] [|[| |] sig]]; try discriminate. injection E as <-.
           inversion H as [|s0 x0 sig0 xs0 H0 H1]; subst. inversion H1 as [|s1 x1 sig1 xs1 H2 H3]; subst.
           cbn. cbn in H0, H2. rewrite H0. exact H2.
        -- destruct sig as [|[| |] ps]; try discriminate.
           destruct (soB ps G0) as [R|] eqn:Eg; [|discriminate].
           destruct (soB ps H0) as [R'|] eqn:Eh; [|discriminate].
           destruct (sort3_beq R R') eqn:ER; [|discriminate]. apply sort3_beq_eq in ER. subst R'. injection E as <-.
           inversion H as [|s0 v sig0 ps' Hv Hps]; subst. cbn [srtB] in Hv. change (Fk (Sm (Fk G0 H0)) Lf) with (brecT G0 H0).
           rewrite evB_br. cbn [csz] in Hs. destruct (isbool_inv v Hv) as [-> | ->]; cbn [isttV ttV ffV].
           ++ exact (proj1 (IH G0 ltac:(lia)) ps R ps' Eg Hps).
           ++ exact (proj1 (IH H0 ltac:(lia)) ps R ps' Eh Hps).
      * cbn [csz] in Hs. destruct b as [|w|b1 b2].
        -- cbn [soB] in E. destruct (soBs sig T) as [sg|] eqn:Eg; [|discriminate].
           rewrite evB_cp. apply (proj1 (IH H0 ltac:(lia)) sg s _ E).
           exact (proj2 (IH T ltac:(lia)) sig sg xs Eg H).
        -- cbn [soB] in E. destruct sig as [|[| |] ps]; try discriminate.
           destruct (soB ps H0) as [R|] eqn:Eg; [|discriminate].
           destruct (soB (SN :: R :: ps) T) as [R'|] eqn:Eh; [|discriminate].
           destruct (sort3_beq R R') eqn:ER; [|discriminate]. apply sort3_beq_eq in ER. subst R'. injection E as <-.
           inversion H as [|s0 v sig0 ps' Hv Hps]; subst. rewrite evB_rc.
           destruct (isnum_num v Hv) as [m ->]. clear Hv H. induction m as [|m IHm].
           ++ exact (proj1 (IH H0 ltac:(lia)) ps R ps' Eg Hps).
           ++ cbn [num rvB]. apply (proj1 (IH T ltac:(lia)) (SN :: R :: ps) R _ Eh).
              constructor; [apply num_isnum|constructor; [exact IHm|exact Hps]].
        -- cbn [soB] in E. destruct sig as [|[| |] ps]; try discriminate.
           destruct (soB ps H0) as [R|] eqn:Eg; [|discriminate].
           destruct (soB (SN :: SL :: R :: ps) T) as [R'|] eqn:Eh; [|discriminate].
           destruct (sort3_beq R R') eqn:ER; [|discriminate]. apply sort3_beq_eq in ER. subst R'. injection E as <-.
           inversion H as [|s0 v sig0 ps' Hv Hps]; subst. rewrite evB_lc.
           destruct (islst_lst v Hv) as [l ->]. clear Hv H. induction l as [|y l IHl].
           ++ exact (proj1 (IH H0 ltac:(lia)) ps R ps' Eg Hps).
           ++ cbn [lst lvB]. apply (proj1 (IH T ltac:(lia)) (SN :: SL :: R :: ps) R _ Eh).
              constructor; [apply num_isnum|constructor; [apply lst_islst|constructor; [exact IHl|exact Hps]]].
  - intros sig sg xs E H. destruct t as [|u|a b]; cbn [soBs] in E; try discriminate.
    + injection E as <-. constructor.
    + cbn [csz] in Hs. destruct (soB sig a) as [s|] eqn:Ea; [|discriminate].
      destruct (soBs sig b) as [sg'|] eqn:Eb; [|discriminate]. injection E as <-.
      cbn [evBs]. constructor; [exact (proj1 (IH a ltac:(lia)) sig s xs Ea H)|exact (proj2 (IH b ltac:(lia)) sig sg' xs Eb H)].
Qed.
Lemma soB_ok : forall t sig s xs, soB sig t = Some s -> sortedB sig xs -> srtB s (evB t xs).
Proof. intros t. exact (proj1 (soB_ok_n _ t (le_n _))). Qed.
Lemma soBs_ok : forall T sig sg xs, soBs sig T = Some sg -> sortedB sig xs -> sortedB sg (evBs T xs).
Proof. intros T. exact (proj2 (soB_ok_n _ T (le_n _))). Qed.

(** ** Statements at a signature: tags Lf (number), a stem (list), a fork (boolean). *)
Fixpoint tagsOfB (L : Combination) : list sort3 :=
  match L with Fk t L => (match t with Lf => SN | Sm _ => SL | Fk _ _ => SB end) :: tagsOfB L | _ => [] end.
Definition sigOfB (Sg : Combination) : list sort3 := match Sg with Sm L => tagsOfB L | _ => [] end.
Definition holdsB (Sg A B : Combination) : Prop :=
  match Sg with Fk _ _ => UB A B | _ => forall xs, sortedB (sigOfB Sg) xs -> evB A xs = evB B xs end.
Definition holdsTsB (Sg T T2 : Combination) : Prop :=
  match Sg with Fk _ _ => forall xs, evBs T xs = evBs T2 xs | _ => forall xs, sortedB (sigOfB Sg) xs -> evBs T xs = evBs T2 xs end.

Fixpoint sorts3_beq (a b : list sort3) : bool :=
  match a, b with [], [] => true | x :: a, y :: b => sort3_beq x y && sorts3_beq a b | _, _ => false end.
Lemma sorts3_beq_eq : forall a b, sorts3_beq a b = true -> a = b.
Proof. induction a as [|x a IH]; intros [|y b] E; cbn in E; try discriminate; auto.
  apply andb_true_iff in E as [E1 E2]. apply sort3_beq_eq in E1. subst. f_equal. apply IH, E2. Qed.
Definition instOKB (T N M : Combination) : bool :=
  match soBs (sigOfB M) T with Some sg => sorts3_beq sg (sigOfB N) | None => false end.
Definition numcB (c N : Combination) : bool := match soB (sigOfB N) c with Some SN => true | _ => false end.

(** Terms that do not read the first argument, under evB. *)
Fixpoint indBT (t : Combination) : bool :=
  match t with
  | Lf => true
  | Sm Lf => false
  | Sm (Sm n) => match n with Sm _ => true | _ => false end
  | Fk (Sm Lf) Lf => false
  | Fk (Sm (Fk _ _)) Lf => false
  | Fk (Fk H T) Lf => indBTs T
  | Fk (Fk _ _) (Sm _) => false
  | Fk (Fk _ _) (Fk _ _) => false
  | _ => true
  end
with indBTs (T : Combination) : bool := match T with Fk a T => indBT a && indBTs T | _ => true end.

Lemma indBT_ev_n : forall n t, csz t <= n ->
  (indBT t = true -> forall x y rest, evB t (x :: rest) = evB t (y :: rest)) /\
  (indBTs t = true -> forall x y rest, evBs t (x :: rest) = evBs t (y :: rest)).
Proof.
  induction n as [|n IH]; intros t Hs; [destruct t; cbn in Hs; lia|].
  destruct t as [|u|a b]; split; intros E x y rest; cbn [indBT indBTs] in E; try reflexivity.
  - destruct u as [|[|m|m1 m2]|u1 u2]; try discriminate; reflexivity.
  - destruct a as [|a1|H T]; [destruct b; reflexivity| |].
    + destruct a1; destruct b; try discriminate; reflexivity.
    + destruct b as [|w|b1 b2]; try discriminate.
      rewrite !evB_cp. f_equal. apply (proj2 (IH T ltac:(cbn [csz] in Hs; lia))); exact E.
  - cbn [evBs]. apply andb_true_iff in E as [E1 E2].
    rewrite (proj1 (IH a ltac:(cbn [csz] in Hs; lia)) E1 x y rest), (proj2 (IH b ltac:(cbn [csz] in Hs; lia)) E2 x y rest).
    reflexivity.
Qed.
Lemma indBTs_ev : forall T x y rest, indBTs T = true -> evBs T (x :: rest) = evBs T (y :: rest).
Proof. intros T x y rest E. exact (proj2 (indBT_ev_n (csz T) T (le_n _)) E x y rest). Qed.

Lemma prsLt_evB : forall L i pre rest, length pre = i -> length rest = length (tagsOfB L) ->
  evBs (prsLt (tg i) L) (pre ++ rest) = rest.
Proof.
  induction L as [|L0 _|t _ L IH]; intros i pre rest Hp Hr; cbn [prsLt tagsOfB length] in *;
    [destruct rest; [reflexivity|discriminate]|destruct rest; [reflexivity|discriminate]|].
  destruct rest as [|r rest]; [discriminate|]. cbn [evBs]. f_equal.
  - cbn [evB]. rewrite tg_natOf, app_nth2 by lia. replace (i - length pre) with 0 by lia. reflexivity.
  - replace (pre ++ r :: rest) with ((pre ++ [r]) ++ rest) by (rewrite <- app_assoc; reflexivity).
    change (Sm (tg i)) with (tg (S i)). apply IH; [rewrite length_app; cbn; lia|cbn in Hr; lia].
Qed.

(** The two premises of the boolean case. *)
Definition bcaseT (f G ps L : Combination) : Combination :=
  Fk (Fk (cpT f (Fk ttT (prsLt (tg 1) L))) (cpT G ps)) (Sm (Fk (Fk Lf Lf) L)).
Definition bcaseF (f H ps L : Combination) : Combination :=
  Fk (Fk (cpT f (Fk ffT (prsLt (tg 1) L))) (cpT H ps)) (Sm (Fk (Fk Lf Lf) L)).

Lemma sortedB_cons_inv : forall s sig xs, sortedB (s :: sig) xs -> exists v rs, xs = v :: rs /\ srtB s v /\ sortedB sig rs.
Proof. intros s sig xs H. inversion H; subst. eauto. Qed.
Lemma sortedB_len : forall sig xs, sortedB sig xs -> length xs = length sig.
Proof. intros sig xs H; induction H; cbn; auto. Qed.

(** Induction on a number. *)
Lemma hB_indN : forall L f G H ps, indBTs ps = true ->
  holdsB (Sm (Fk Lf L)) (cpT f (Fk Lf (prsLt (tg 1) L))) (cpT G ps) ->
  holdsB (Sm (Fk Lf L)) (cpT f (Fk (cpT (Sm Lf) (Fk P0 Lf)) (prsLt (tg 1) L))) (cpT H (Fk P0 (Fk f ps))) ->
  holdsB (Sm (Fk Lf L)) f (cpT (rcT G H) (Fk P0 ps)).
Proof.
  intros L f G H ps Hi Hb Hst xs Sx. cbn [holdsB sigOfB tagsOfB] in *.
  destruct (sortedB_cons_inv _ _ _ Sx) as [v [rs [-> [Nv Nr]]]].
  pose proof (sortedB_len _ _ Nr) as Lr.
  unfold cpT, rcT, P0 in *. rewrite evB_cp. change (evBs (Fk (Sm (Sm Lf)) ps) (v :: rs)) with (v :: evBs ps (v :: rs)).
  change (evB f (v :: rs) = rvB G H (evBs ps (v :: rs)) v).
  rewrite (indBTs_ev ps v Lv rs Hi). destruct (isnum_num v Nv) as [m ->]. clear Nv Sx.
  induction m as [|m IH].
  - pose proof (Hb (Lv :: rs) ltac:(constructor; [reflexivity|exact Nr])) as B.
    rewrite !evB_cp in B. cbn [evBs] in B. pose proof (prsLt_evB L 1 [Lv] rs eq_refl Lr) as PR; cbn [app] in PR; rewrite PR in B; clear PR. exact B.
  - pose proof (Hst (num m :: rs) ltac:(constructor; [apply num_isnum|exact Nr])) as St.
    rewrite !evB_cp in St. cbn [evBs] in St. pose proof (prsLt_evB L 1 [num m] rs eq_refl Lr) as PR; cbn [app] in PR; rewrite PR in St; clear PR.
    rewrite evB_cp in St. cbn [evBs evB hd natOf nth] in St.
    cbn [num]. change (evB f (Sv (num m) :: rs) = evB H (num m :: rvB G H (evBs ps (Lv :: rs)) (num m) :: evBs ps (Lv :: rs))).
    rewrite St, IH, (indBTs_ev ps (num m) Lv rs Hi). reflexivity.
Qed.

(** Induction on a list. *)
Lemma hB_indL : forall u L f G H ps, indBTs ps = true ->
  holdsB (Sm (Fk (Sm u) L)) (cpT f (Fk nilT (prsLt (tg 1) L))) (cpT G ps) ->
  holdsB (Sm (Fk Lf (Fk (Sm Lf) L)))
    (cpT f (Fk (cpT consT (Fk P0 (Fk Pr1 Lf))) (prsLt (tg 2) L)))
    (cpT H (Fk P0 (Fk Pr1 (Fk (cpT f (Fk Pr1 (prsLt (tg 2) L))) (mapcpT ps (Fk Pr1 (prsLt (tg 2) L))))))) ->
  holdsB (Sm (Fk (Sm u) L)) f (cpT (lrecT G H) (Fk P0 ps)).
Proof.
  intros u L f G H ps Hi Hb Hst xs Sx. cbn [holdsB sigOfB tagsOfB] in *.
  destruct (sortedB_cons_inv _ _ _ Sx) as [v [rs [-> [Nv Nr]]]].
  pose proof (sortedB_len _ _ Nr) as Lr.
  unfold cpT, lrecT, P0 in *. rewrite evB_cp. change (evBs (Fk (Sm (Sm Lf)) ps) (v :: rs)) with (v :: evBs ps (v :: rs)).
  change (evB f (v :: rs) = lvB G H (evBs ps (v :: rs)) v).
  rewrite (indBTs_ev ps v Lv rs Hi). destruct (islst_lst v Nv) as [l ->]. clear Nv Sx.
  induction l as [|y l IH].
  - pose proof (Hb (Lv :: rs) ltac:(constructor; [reflexivity|exact Nr])) as B.
    rewrite !evB_cp in B. cbn [evBs] in B. pose proof (prsLt_evB L 1 [Lv] rs eq_refl Lr) as PR; cbn [app] in PR; rewrite PR in B; clear PR.
    cbn [evB] in B. exact B.
  - pose proof (Hst (num y :: lst l :: rs) ltac:(constructor; [apply num_isnum|constructor; [apply lst_islst|exact Nr]])) as St.
    rewrite !evB_cp in St. cbn [evBs] in St. rewrite !evB_cp in St. cbn [evBs] in St.
    rewrite mapcpT_evB in St. cbn [evBs] in St.
    pose proof (prsLt_evB L 2 [num y; lst l] rs eq_refl Lr) as PR; cbn [app] in PR; rewrite PR in St; clear PR.
    unfold consT, Pr1 in St. cbn [evB hd natOf nth] in St.
    cbn [lst]. change (evB f (Fv (num y) (lst l) :: rs) =
      evB H (num y :: lst l :: lvB G H (evBs ps (Lv :: rs)) (lst l) :: evBs ps (Lv :: rs))).
    rewrite St, IH, (indBTs_ev ps (lst l) Lv rs Hi). reflexivity.
Qed.

(** The boolean case.  No independence condition is needed: each premise is
    used at the very argument list of the conclusion. *)
Lemma hB_bcase : forall L f G H ps,
  holdsB (Sm (Fk (Fk Lf Lf) L)) (cpT f (Fk ttT (prsLt (tg 1) L))) (cpT G ps) ->
  holdsB (Sm (Fk (Fk Lf Lf) L)) (cpT f (Fk ffT (prsLt (tg 1) L))) (cpT H ps) ->
  holdsB (Sm (Fk (Fk Lf Lf) L)) f (cpT (brecT G H) (Fk P0 ps)).
Proof.
  intros L f G H ps Ht Hf xs Sx. cbn [holdsB sigOfB tagsOfB] in *.
  destruct (sortedB_cons_inv _ _ _ Sx) as [v [rs [-> [Nv Nr]]]].
  pose proof (sortedB_len _ _ Nr) as Lr.
  pose proof (Ht _ Sx) as T1. pose proof (Hf _ Sx) as F1.
  unfold cpT in *. rewrite !evB_cp in T1, F1. rewrite evB_cp. cbn [evBs] in T1, F1 |- *.
  pose proof (prsLt_evB L 1 [v] rs eq_refl Lr) as PR; cbn [app] in PR; rewrite PR in T1, F1; clear PR.
  rewrite evB_br. unfold P0. cbn [evB natOf nth].
  cbn [srtB] in Nv. destruct (isbool_inv v Nv) as [-> | ->]; cbn [isttV ttV ffV evB] in *.
  - exact T1.
  - exact F1.
Qed.

Fixpoint chkB (C : Combination) : option Combination :=
  match C with
  | Fk tag P =>
    match tag with
    | Lf => match P with Fk A N => Some (Fk (Fk A A) N) | _ => None end
    | Sm t1 =>
      match t1 with
      | Lf => match chkB P with Some (Fk (Fk A B) N) => Some (Fk (Fk B A) N) | _ => None end
      | Sm t2 =>
        match t2 with
        | Lf => match P with Fk A N => match lawLB A with Some B => Some (Fk (Fk A B) N) | None => None end | _ => None end
        | Sm t3 =>
          match t3 with
          | Lf =>
            match P with
            | Fk C1 C2 =>
              match chkB C1 with
              | Some (Fk (Fk A B) N) =>
                match chkB C2 with
                | Some (Fk (Fk B2 D) N2) => if ceqT (Fk B N) (Fk B2 N2) then Some (Fk (Fk A D) N) else None
                | _ => None end
              | _ => None end
            | _ => None end
          | Sm t4 =>
            match t4 with
            | Lf =>
              match P with
              | Fk H CN => match CN with
                           | Fk Cs N => match chksB Cs N with Some (Fk T T2) => Some (Fk (Fk (cpT H T) (cpT H T2)) N) | _ => None end
                           | _ => None end
              | _ => None end
            | Sm t5 =>
              match t5 with
              | Lf =>
                match P with
                | Fk C1 T => match chkB C1 with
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
                            match chkB Cb with
                            | Some Sb =>
                              match Sb with
                              | Fk _ Sg =>
                                match Sg with
                                | Sm SL0 =>
                                  match SL0 with
                                  | Fk tg0 L =>
                                    match tg0 with
                                    | Lf =>
                                      match chkB Cs with
                                      | Some Ss =>
                                        if indBTs ps && ceqT Sb (baseN f G ps L) && ceqT Ss (stepN f H ps L)
                                        then Some (Fk (Fk f (cpT (rcT G H) (Fk P0 ps))) Sg) else None
                                      | None => None end
                                    | _ => None end
                                  | _ => None end
                                | _ => None end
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
                    | Fk C1 N2 => match chkB C1 with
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
                          match chkB C1 with
                          | Some (Fk (Fk A B) N) =>
                            match N with
                            | Fk _ _ => None
                            | _ => match M with
                                   | Fk _ _ => None
                                   | _ => if instOKB T N M then Some (Fk (Fk (cpT A T) (cpT B T)) M) else None end
                            end
                          | _ => None end
                        | _ => None end
                      | _ => None end
                  | Sm t9 =>
                    match t9 with
                    | Lf =>
                      match P with
                      | Fk CC AB =>
                        match CC with
                        | Fk C0 C1 =>
                          match AB with
                          | Fk A B =>
                            match A with
                            | Fk A1 A2 =>
                              match A2 with
                              | Lf =>
                                match A1 with
                                | Fk Hd T =>
                                  match Hd with
                                  | Fk GH W =>
                                    match W with
                                    | Sm _ =>
                                      match GH with
                                      | Fk G H =>
                                        match T with
                                        | Fk c ps =>
                                          match chkB C0 with
                                          | Some (Fk S0 N) =>
                                            match N with
                                            | Fk _ _ => None
                                            | _ =>
                                              match chkB C1 with
                                              | Some S1 =>
                                                if numcB c N && ceqT S0 (Fk (cpT G (replTs c ps)) (replT c B))
                                                   && ceqT S1 (Fk (Fk (cpT H (Fk (pcT c) (Fk (cpT Hd (Fk (pcT c) ps)) ps))) B) N)
                                                then Some (Fk (Fk A B) N) else None
                                              | None => None end
                                            end
                                          | _ => None end
                                        | _ => None end
                                      | _ => None end
                                    | _ => None end
                                  | _ => None end
                                | _ => None end
                              | _ => None end
                            | _ => None end
                          | _ => None end
                        | _ => None end
                      | _ => None end
                    | Sm t10 =>
                      match t10 with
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
                                  match chkB Cb with
                                  | Some Sb =>
                                    match Sb with
                                    | Fk _ Sg =>
                                      match Sg with
                                      | Sm SL0 =>
                                        match SL0 with
                                        | Fk tg0 L =>
                                          match tg0 with
                                          | Sm _ =>
                                            match chkB Cs with
                                            | Some Ss =>
                                              if indBTs ps && ceqT Sb (baseL f G ps L) && ceqT Ss (stepL f H ps L)
                                              then Some (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) Sg) else None
                                            | None => None end
                                          | _ => None end
                                        | _ => None end
                                      | _ => None end
                                    | _ => None end
                                  | None => None end
                                | _ => None end
                              | _ => None end
                            | _ => None end
                          | _ => None end
                        | _ => None end
                      | Sm t11 =>
                        match t11 with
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
                                    match chkB Cb with
                                    | Some Sb =>
                                      match Sb with
                                      | Fk _ Sg =>
                                        match Sg with
                                        | Sm SL0 =>
                                          match SL0 with
                                          | Fk tg0 L =>
                                            match tg0 with
                                            | Fk _ _ =>
                                              match chkB Cs with
                                              | Some Ss =>
                                                if ceqT Sb (bcaseT f G ps L) && ceqT Ss (bcaseF f H ps L)
                                                then Some (Fk (Fk f (cpT (brecT G H) (Fk P0 ps))) Sg) else None
                                              | None => None end
                                            | _ => None end
                                          | _ => None end
                                        | _ => None end
                                      | _ => None end
                                    | None => None end
                                  | _ => None end
                                | _ => None end
                              | _ => None end
                            | _ => None end
                          | _ => None end
                        | _ => None end
                      | Fk _ _ => None end
                    | Fk _ _ => None end
                  | Fk _ _ => None end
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
with chksB (Cs N : Combination) : option Combination :=
  match Cs with
  | Lf => Some (Fk Lf Lf)
  | Fk C1 Cs1 =>
    match chkB C1 with
    | Some (Fk (Fk A B) N1) =>
      match chksB Cs1 N with
      | Some (Fk T T2) => if ceqT N1 N then Some (Fk (Fk A T) (Fk B T2)) else None
      | _ => None end
    | _ => None end
  | _ => None
  end.

(** ** Soundness of the rules *)
Lemma hB_refl : forall N A, holdsB N A A. Proof. intros [| |] A; cbn [holdsB]; unfold UB; intros; reflexivity. Qed.
Lemma hB_sym : forall N A B, holdsB N A B -> holdsB N B A.
Proof. intros [| |] A B H; cbn [holdsB holdsTsB] in *; unfold UB in *; intros xs; try (intros S; symmetry; apply H; exact S); symmetry; apply H. Qed.
Lemma hB_trans : forall N A B D, holdsB N A B -> holdsB N B D -> holdsB N A D.
Proof. intros [| |] A B D H1 H2; cbn [holdsB holdsTsB] in *; unfold UB in *; intros xs; try (intros S; rewrite (H1 xs S); apply H2, S); rewrite (H1 xs); apply H2. Qed.
Lemma hB_law : forall N A B, lawLB A = Some B -> holdsB N A B.
Proof. intros [| |] A B E; cbn [holdsB]; unfold UB; intros xs; try intros _; symmetry; exact (lawLB_ev A B E xs). Qed.
Lemma hB_congT : forall N H T T2, holdsTsB N T T2 -> holdsB N (cpT H T) (cpT H T2).
Proof. intros [| |] H T T2 U; cbn [holdsB holdsTsB] in *; unfold UB in *; unfold cpT; intros xs; try intros S; rewrite !evB_cp;
  [rewrite (U xs S)|rewrite (U xs S)|rewrite (U xs)]; reflexivity. Qed.
Lemma hB_congH : forall a b H H2 T, holdsB (Fk a b) H H2 -> holdsB (Fk a b) (cpT H T) (cpT H2 T).
Proof. intros a b H H2 T U xs. cbn [holdsB] in U; unfold UB in *. unfold cpT. rewrite !evB_cp. apply U. Qed.
Lemma hB_weaken : forall a b N A B, holdsB (Fk a b) A B -> holdsB N A B.
Proof. intros a b [| |] A B U; cbn [holdsB holdsTsB] in *; unfold UB in *; intros xs; try intros _; apply U. Qed.
Lemma hTsB_nil : forall N, holdsTsB N Lf Lf. Proof. intros [| |]; cbn [holdsTsB]; intros xs; try intros _; reflexivity. Qed.
Lemma hTsB_cons : forall N A B T T2, holdsB N A B -> holdsTsB N T T2 -> holdsTsB N (Fk A T) (Fk B T2).
Proof. intros [| |] A B T T2 U Us; cbn [holdsB holdsTsB] in *; unfold UB in *; intros xs; try intros S; cbn [evBs];
  [rewrite (U xs S), (Us xs S)|rewrite (U xs S), (Us xs S)|rewrite (U xs), (Us xs)]; reflexivity. Qed.

Lemma hB_inst : forall N M A B T, instOKB T N M = true ->
  match N with Fk _ _ => False | _ => True end -> match M with Fk _ _ => False | _ => True end ->
  holdsB N A B -> holdsB M (cpT A T) (cpT B T).
Proof.
  intros N M A B T E HN HM U.
  assert (U' : forall xs, sortedB (sigOfB N) xs -> evB A xs = evB B xs) by (destruct N; [exact U|exact U|contradiction]).
  unfold instOKB in E. destruct (soBs (sigOfB M) T) as [sg|] eqn:Es; [|discriminate]. apply sorts3_beq_eq in E. subst sg.
  assert (G : forall xs, sortedB (sigOfB M) xs -> evB (cpT A T) xs = evB (cpT B T) xs).
  { intros xs Sx. unfold cpT. rewrite !evB_cp. apply U'. exact (soBs_ok T _ _ xs Es Sx). }
  destruct M; [exact G|exact G|contradiction].
Qed.

Lemma replTB_ev_n : forall n t, csz t <= n -> forall c xs, evB c xs = Lv ->
  evB (replT c t) xs = evB t xs /\ evBs (replTs c t) xs = evBs t xs.
Proof.
  induction n as [|n IH]; intros t Hs c xs Hc; [destruct t; cbn in Hs; lia|].
  split.
  - destruct t as [|u|a b]; cbn [replT]; destruct (ceqT _ c) eqn:E;
      try (apply ceqT_true in E; subst; rewrite Hc; reflexivity); try reflexivity.
    destruct a as [|a1|H T]; try reflexivity. destruct b as [|w|b1 b2]; try reflexivity.
    cbn [csz] in Hs. cbv beta iota. rewrite !evB_cp.
    rewrite (proj2 (IH T ltac:(lia) c xs Hc)). reflexivity.
  - destruct t as [|u|a b]; cbn [replTs evBs]; try reflexivity. cbn [csz] in Hs.
    rewrite (proj1 (IH a ltac:(lia) c xs Hc)), (proj2 (IH b ltac:(lia) c xs Hc)). reflexivity.
Qed.

Lemma hB_cases : forall N G H w c ps B, numcB c N = true ->
  match N with Fk _ _ => False | _ => True end ->
  holdsB N (cpT G (replTs c ps)) (replT c B) ->
  holdsB N (cpT H (Fk (pcT c) (Fk (cpT (Fk (Fk G H) (Sm w)) (Fk (pcT c) ps)) ps))) B ->
  holdsB N (cpT (Fk (Fk G H) (Sm w)) (Fk c ps)) B.
Proof.
  intros N G H w c ps B Nc HN U0 U1.
  assert (G0 : forall xs, sortedB (sigOfB N) xs -> evB (cpT G (replTs c ps)) xs = evB (replT c B) xs)
    by (destruct N; [exact U0|exact U0|contradiction]).
  assert (G1 : forall xs, sortedB (sigOfB N) xs ->
     evB (cpT H (Fk (pcT c) (Fk (cpT (Fk (Fk G H) (Sm w)) (Fk (pcT c) ps)) ps))) xs = evB B xs)
    by (destruct N; [exact U1|exact U1|contradiction]).
  unfold numcB in Nc. destruct (soB (sigOfB N) c) as [[| |]|] eqn:Es; try discriminate.
  assert (Gl : forall xs, sortedB (sigOfB N) xs -> evB (cpT (Fk (Fk G H) (Sm w)) (Fk c ps)) xs = evB B xs).
  { intros xs Sx. pose proof (soB_ok c _ _ xs Es Sx) as Ncv. cbn [srtB] in Ncv.
    destruct (isnum_num _ Ncv) as [[|m] Ec].
    - pose proof (G0 xs Sx) as E0. unfold cpT in *. rewrite evB_cp in *.
      rewrite (proj2 (replTB_ev_n (csz ps) ps (le_n _) c xs Ec)) in E0.
      rewrite (proj1 (replTB_ev_n (csz B) B (le_n _) c xs Ec)) in E0.
      cbn [evBs]. rewrite Ec. cbn [num]. rewrite evB_rc. exact E0.
    - pose proof (G1 xs Sx) as E1.
      assert (Ep : evB (pcT c) xs = num m)
        by (unfold pcT, cpT, predT, rcT; rewrite evB_cp; cbn [evBs]; rewrite Ec; reflexivity).
      unfold cpT in E1. rewrite evB_cp in E1. cbn [evBs] in E1. rewrite evB_cp in E1. cbn [evBs] in E1.
      rewrite Ep in E1. rewrite evB_rc in E1.
      unfold cpT. rewrite evB_cp. cbn [evBs]. rewrite Ec. rewrite evB_rc. cbn [rvB]. exact E1. }
  destruct N; [exact Gl|exact Gl|contradiction].
Qed.

Lemma chkB_sound_n : forall n C, csz C <= n ->
  (forall S, chkB C = Some S -> exists A B N, S = Fk (Fk A B) N /\ holdsB N A B) /\
  (forall N S, chksB C N = Some S -> exists T T2, S = Fk T T2 /\ holdsTsB N T T2).
Proof.
  induction n as [|n IH]; intros C Hs; [destruct C; cbn in Hs; lia|].
  split; [intros S E|intros N0 S E]; destruct C as [|C0|C1 C2]; cbn [chkB chksB] in E; try discriminate;
  repeat match type of E with
  | context [match ?x with _ => _ end] => let V := fresh "V" in destruct x eqn:V; try discriminate E
  | context [if ?x then _ else _] => let V := fresh "V" in destruct x eqn:V; try discriminate E
  end;
  injection E as <-;
  repeat match goal with
  | V : _ && _ = true |- _ => apply andb_true_iff in V as [? ?]
  | V : ceqT ?a ?b = true |- _ => apply ceqT_true in V; unfold baseN, stepN, baseL, stepL, bcaseT, bcaseF in V; first [injection V as; subst | subst]
  | V : chkB ?D = Some _ |- _ =>
      let K := fresh "K" in let U := fresh "U" in
      destruct (proj1 (IH D ltac:(cbn [csz] in Hs; lia)) _ V) as [? [? [? [K U]]]]; injection K as; subst; clear V
  | V : chksB ?D ?M = Some _ |- _ =>
      let K := fresh "K" in let U := fresh "U" in
      destruct (proj2 (IH D ltac:(cbn [csz] in Hs; lia)) _ _ V) as [? [? [K U]]]; injection K as; subst; clear V
  end.
  all: try (do 3 eexists; split; [reflexivity|]); try (do 2 eexists; split; [reflexivity|]).
  all: first [ apply hB_refl | apply hB_sym; assumption | apply hB_law; assumption
             | eapply hB_trans; eassumption | apply hB_congT; assumption | apply hB_congH; assumption
             | eapply hB_weaken; eassumption | apply hB_indN; assumption | apply hB_indL; assumption
             | apply hB_bcase; assumption
             | eapply hB_inst; [eassumption|exact I|exact I|eassumption]
             | eapply hB_cases; [eassumption|exact I|eassumption|eassumption]
             | apply hTsB_nil | apply hTsB_cons; assumption ].
Qed.

Theorem chkB_sound : forall C A B N, chkB C = Some (Fk (Fk A B) N) -> holdsB N A B.
Proof.
  intros C A B N E. destruct (proj1 (chkB_sound_n (csz C) C (le_n _)) _ E) as [A' [B' [N' [K U]]]].
  injection K as -> -> ->. exact U.
Qed.

(** ** Connectives as terms *)
Definition notR : Combination := brecT ffT ttT.                    (** not b *)
Definition andR : Combination := brecT P0 ffT.                     (** and (b, c) *)
Definition orR : Combination := brecT ttT P0.                      (** or (b, c) *)
Definition impR' : Combination := brecT P0 ttT.                    (** b implies c *)
Definition iteR : Combination := brecT P0 Pr1.                     (** if b then x else y *)
Definition not1 (a : Combination) : Combination := cpT notR (Fk a Lf).
Definition and2 (a b : Combination) : Combination := cpT andR (Fk a (Fk b Lf)).
Definition or2 (a b : Combination) : Combination := cpT orR (Fk a (Fk b Lf)).
Definition imp2 (a b : Combination) : Combination := cpT impR' (Fk a (Fk b Lf)).
Definition ite3 (b x y : Combination) : Combination := cpT iteR (Fk b (Fk x (Fk y Lf))).
Definition eqbR : Combination := brecT P0 (not1 P0).               (** b == c on booleans *)
Definition eqb2 (a b : Combination) : Combination := cpT eqbR (Fk a (Fk b Lf)).

Lemma evB_not : forall v xs, isbool v = true -> evB (not1 P0) (v :: xs) = (if isttV v then ffV else ttV).
Proof. intros v xs H. destruct (isbool_inv v H) as [-> | ->]; reflexivity. Qed.
Lemma evB_and : forall b c xs, evB (and2 P0 Pr1) (b :: c :: xs) = if isttV b then c else ffV.
Proof. intros b c xs. reflexivity. Qed.
