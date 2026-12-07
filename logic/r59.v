(** * r59 (2026-12-03): lists in the tree logic.
    As r28 did for the terms of the Boyer-Moore prover, the tree logic of
    r42-r58 gains lists.  Values are trees (r28's tr): a number is a stem
    spine, a list a right spine of forks whose left branches are numbers.
    Terms, read by [evL] at every argument list, are r42's terms and three more:
      Fk Lf Lf                nil (evaluates to the leaf, as zero does)
      Fk (Sm Lf) Lf           cons: Fv (x0, x1)
      Fk (Fk G H) (Fk _ _)    list recursion on the first argument:
                              [] -> G ps,  y :: ys -> H (y, ys, r ys, ps)
    Evaluation is total, so the laws hold at every argument list; sorts
    (number, list) matter only for induction, instances and the case split.
    A statement Fk (Fk A B) Sg holds, for Sg a fork, at every argument list;
    otherwise at every argument list of the signature sigOf Sg. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree.
From Reflect Require Import r28 r42 r45 r48 r51 r53.

Definition nilT : Combination := Fk Lf Lf.
Definition consT : Combination := Fk (Sm Lf) Lf.

Fixpoint evL (A : Combination) (xs : list tr) {struct A} : tr :=
  match A with
  | Lf => Lv
  | Sm Lf => Sv (hd Lv xs)
  | Sm (Sm n) => nth (natOf n) xs Lv
  | Fk (Sm Lf) Lf => Fv (nth 0 xs Lv) (nth 1 xs Lv)
  | Fk (Fk H T) Lf =>
      evL H ((fix evLs (T : Combination) : list tr := match T with Fk t T => evL t xs :: evLs T | _ => [] end) T)
  | Fk (Fk G H) (Sm _) =>
      (fix r (v : tr) : tr := match v with Sv u => evL H (u :: r u :: tl xs) | _ => evL G (tl xs) end) (hd Lv xs)
  | Fk (Fk G H) (Fk _ _) =>
      (fix r (v : tr) : tr := match v with Fv a b => evL H (a :: b :: r b :: tl xs) | _ => evL G (tl xs) end) (hd Lv xs)
  | _ => Lv
  end.
Fixpoint evLs (T : Combination) (xs : list tr) : list tr := match T with Fk t T => evL t xs :: evLs T xs | _ => [] end.

Lemma evL_cp : forall H T xs, evL (Fk (Fk H T) Lf) xs = evL H (evLs T xs).
Proof. intros H T xs. cbn [evL]. f_equal. induction T; cbn; auto. f_equal. exact IHT2. Qed.
Definition rvL (G H : Combination) (ps : list tr) : tr -> tr :=
  fix r (v : tr) : tr := match v with Sv u => evL H (u :: r u :: ps) | _ => evL G ps end.
Definition lvL (G H : Combination) (ps : list tr) : tr -> tr :=
  fix r (v : tr) : tr := match v with Fv a b => evL H (a :: b :: r b :: ps) | _ => evL G ps end.
Lemma evL_rc : forall G H w v ps, evL (Fk (Fk G H) (Sm w)) (v :: ps) = rvL G H ps v.
Proof. reflexivity. Qed.
Lemma evL_lc : forall G H a b v ps, evL (Fk (Fk G H) (Fk a b)) (v :: ps) = lvL G H ps v.
Proof. reflexivity. Qed.
Lemma evL_rc' : forall G H w xs, evL (Fk (Fk G H) (Sm w)) xs = rvL G H (tl xs) (hd Lv xs).
Proof. reflexivity. Qed.
Lemma evL_lc' : forall G H a b xs, evL (Fk (Fk G H) (Fk a b)) xs = lvL G H (tl xs) (hd Lv xs).
Proof. reflexivity. Qed.

Lemma nthT_evL : forall n T xs, evL (nthT n T) xs = nth (natOf n) (evLs T xs) Lv.
Proof. induction n; intros [| |t T] xs; cbn; auto. Qed.
Lemma mapcpT_evL : forall T0 T xs, evLs (mapcpT T0 T) xs = evLs T0 (evLs T xs).
Proof. induction T0; intros T xs; cbn [mapcpT evLs]; auto. rewrite evL_cp, IHT0_2. reflexivity. Qed.

Definition UL (A B : Combination) : Prop := forall xs, evL A xs = evL B xs.

(** ** Laws: r42's, and list recursion at nil and at a cons. *)
Lemma lawT_evL : forall A B, lawT A = Some B -> UL B A.
Proof.
  intros A B E xs. unfold lawT in E.
  repeat match type of E with
  | context [match ?x with Lf => _ | Sm _ => _ | Fk _ _ => _ end] => destruct x; try discriminate E
  end.
  all: injection E as <-.
  all: first [ rewrite !evL_cp, mapcpT_evL; reflexivity
             | rewrite evL_cp, nthT_evL; reflexivity
             | rewrite !evL_cp; reflexivity
             | repeat (first [rewrite evL_cp | progress cbn [evLs hd]]); rewrite !evL_rc; reflexivity ].
Qed.

Definition lawLst (A : Combination) : option Combination :=
  match A with
  | Fk A1 A2 =>
    match A2 with
    | Lf =>
      match A1 with
      | Fk Hd T =>
        match Hd with
        | Fk GH W =>
          match W with
          | Fk _ _ =>
            match GH with
            | Fk G H =>
              match T with
              | Fk t R =>
                match t with
                | Lf => Some (cpT G R)
                | Fk t1 t2 =>
                  match t1 with
                  | Lf => match t2 with Lf => Some (cpT G R) | _ => None end
                  | Fk c u =>
                    match t2 with
                    | Lf =>
                      match c with
                      | Fk c1 c2 =>
                        match c1 with
                        | Sm c3 =>
                          match c3 with
                          | Lf =>
                            match c2 with
                            | Lf =>
                              match u with
                              | Fk a u2 =>
                                match u2 with
                                | Fk b u3 =>
                                  match u3 with
                                  | Lf => Some (cpT H (Fk a (Fk b (Fk (cpT Hd (Fk b R)) R))))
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
            | _ => None end
          | _ => None end
        | _ => None end
      | _ => None end
    | _ => None end
  | _ => None
  end.

Lemma lawLst_ev : forall A B, lawLst A = Some B -> UL B A.
Proof.
  intros A B E xs. unfold lawLst in E.
  repeat match type of E with
  | context [match ?x with Lf => _ | Sm _ => _ | Fk _ _ => _ end] => destruct x; try discriminate E
  end.
  all: injection E as <-; unfold cpT.
  all: repeat (first [rewrite evL_cp | progress cbn [evLs hd tl nth]]); rewrite ?evL_lc; reflexivity.
Qed.

(** nil applied to anything is nil *)
Definition lawNil (A : Combination) : option Combination :=
  match A with
  | Fk A1 A2 =>
    match A2 with
    | Lf => match A1 with
            | Fk Hd T => match Hd with
                         | Fk h1 h2 => match h1 with
                                       | Lf => match h2 with Lf => Some nilT | _ => None end
                                       | _ => None end
                         | _ => None end
            | _ => None end
    | _ => None end
  | _ => None
  end.
Lemma lawNil_ev : forall A B, lawNil A = Some B -> UL B A.
Proof.
  intros A B E xs. unfold lawNil in E.
  repeat match type of E with
  | context [match ?x with Lf => _ | Sm _ => _ | Fk _ _ => _ end] => destruct x; try discriminate E
  end.
  injection E as <-. rewrite evL_cp. reflexivity.
Qed.

Definition lawL (A : Combination) : option Combination :=
  match lawNil A with
  | Some B => Some B
  | None => match lawT A with Some B => Some B | None => lawLst A end
  end.
Lemma lawL_ev : forall A B, lawL A = Some B -> UL B A.
Proof.
  intros A B E. unfold lawL in E. destruct (lawNil A) eqn:E0.
  - injection E as <-. exact (lawNil_ev A c E0).
  - destruct (lawT A) eqn:E1.
    + injection E as <-. exact (lawT_evL A c E1).
    + exact (lawLst_ev A B E).
Qed.

(** ** Sorts of terms (r28's so). *)
Fixpoint soT (sig : list sort) (t : Combination) {struct t} : option sort :=
  match t with
  | Lf => Some SN
  | Sm Lf => match sig with SN :: _ => Some SN | _ => None end
  | Sm (Sm n) => nth_error sig (natOf n)
  | Fk Lf Lf => Some SL
  | Fk (Sm Lf) Lf => match sig with SN :: SL :: _ => Some SL | _ => None end
  | Fk (Fk H T) Lf => match soTs sig T with Some sg => soT sg H | None => None end
  | Fk (Fk G H) (Sm _) =>
      match sig with
      | SN :: ps =>
        match soT ps G with
        | Some R => match soT (SN :: R :: ps) H with Some R' => if sort_beq R R' then Some R else None | None => None end
        | None => None end
      | _ => None end
  | Fk (Fk G H) (Fk _ _) =>
      match sig with
      | SL :: ps =>
        match soT ps G with
        | Some R => match soT (SN :: SL :: R :: ps) H with Some R' => if sort_beq R R' then Some R else None | None => None end
        | None => None end
      | _ => None end
  | _ => None
  end
with soTs (sig : list sort) (T : Combination) {struct T} : option (list sort) :=
  match T with
  | Lf => Some []
  | Fk t T => match soT sig t, soTs sig T with Some s, Some sg => Some (s :: sg) | _, _ => None end
  | _ => None
  end.

Lemma so_ok_n : forall n t, csz t <= n ->
  (forall sig s xs, soT sig t = Some s -> sorted sig xs -> srt s (evL t xs)) /\
  (forall sig sg xs, soTs sig t = Some sg -> sorted sig xs -> sorted sg (evLs t xs)).
Proof.
  induction n as [|n IH]; intros t Hs; [destruct t; cbn in Hs; lia|].
  split.
  - intros sig s xs E H. destruct t as [|u|a b].
    + injection E as <-. reflexivity.
    + destruct u as [|m|u1 u2]; cbn [soT] in E; try discriminate.
      * destruct sig as [|[|] sig]; try discriminate. injection E as <-.
        inversion H; subst. cbn. assumption.
      * exact (sorted_nth sig xs _ s H E).
    + cbn [csz] in Hs. destruct a as [|a1|H0 T].
      * destruct b; cbn [soT] in E; try discriminate. injection E as <-. reflexivity.
      * destruct a1; destruct b; cbn [soT] in E; try discriminate.
        destruct sig as [|[|] [|[|] sig]]; try discriminate. injection E as <-.
        inversion H as [|s0 x0 sig0 xs0 H0 H1]; subst. inversion H1 as [|s1 x1 sig1 xs1 H2 H3]; subst.
        cbn. cbn in H0, H2. rewrite H0. exact H2.
      * cbn [csz] in Hs. destruct b as [|w|b1 b2].
        -- cbn [soT] in E. destruct (soTs sig T) as [sg|] eqn:Eg; [|discriminate].
           rewrite evL_cp. apply (proj1 (IH H0 ltac:(lia)) sg s _ E).
           exact (proj2 (IH T ltac:(lia)) sig sg xs Eg H).
        -- cbn [soT] in E. destruct sig as [|[|] ps]; try discriminate.
           destruct (soT ps H0) as [R|] eqn:Eg; [|discriminate].
           destruct (soT (SN :: R :: ps) T) as [R'|] eqn:Eh; [|discriminate].
           destruct (sort_beq R R') eqn:ER; [|discriminate]. apply sort_beq_eq in ER. subst R'. injection E as <-.
           inversion H as [|s0 v sig0 ps' Hv Hps]; subst. rewrite evL_rc.
           destruct (isnum_num v Hv) as [m ->]. clear Hv H. induction m as [|m IHm].
           ++ exact (proj1 (IH H0 ltac:(lia)) ps R ps' Eg Hps).
           ++ cbn [num rvL]. apply (proj1 (IH T ltac:(lia)) (SN :: R :: ps) R _ Eh).
              constructor; [apply num_isnum|constructor; [exact IHm|exact Hps]].
        -- cbn [soT] in E. destruct sig as [|[|] ps]; try discriminate.
           destruct (soT ps H0) as [R|] eqn:Eg; [|discriminate].
           destruct (soT (SN :: SL :: R :: ps) T) as [R'|] eqn:Eh; [|discriminate].
           destruct (sort_beq R R') eqn:ER; [|discriminate]. apply sort_beq_eq in ER. subst R'. injection E as <-.
           inversion H as [|s0 v sig0 ps' Hv Hps]; subst. rewrite evL_lc.
           destruct (islst_lst v Hv) as [l ->]. clear Hv H. induction l as [|y l IHl].
           ++ exact (proj1 (IH H0 ltac:(lia)) ps R ps' Eg Hps).
           ++ cbn [lst lvL]. apply (proj1 (IH T ltac:(lia)) (SN :: SL :: R :: ps) R _ Eh).
              constructor; [apply num_isnum|constructor; [apply lst_islst|constructor; [exact IHl|exact Hps]]].
  - intros sig sg xs E H. destruct t as [|u|a b]; cbn [soTs] in E; try discriminate.
    + injection E as <-. constructor.
    + cbn [csz] in Hs. destruct (soT sig a) as [s|] eqn:Ea; [|discriminate].
      destruct (soTs sig b) as [sg'|] eqn:Eb; [|discriminate]. injection E as <-.
      cbn [evLs]. constructor; [exact (proj1 (IH a ltac:(lia)) sig s xs Ea H)|exact (proj2 (IH b ltac:(lia)) sig sg' xs Eb H)].
Qed.
Lemma so_ok : forall t sig s xs, soT sig t = Some s -> sorted sig xs -> srt s (evL t xs).
Proof. intros t. exact (proj1 (so_ok_n _ t (le_n _))). Qed.
Lemma sos_ok : forall T sig sg xs, soTs sig T = Some sg -> sorted sig xs -> sorted sg (evLs T xs).
Proof. intros T. exact (proj2 (so_ok_n _ T (le_n _))). Qed.

(** ** Statements at a signature *)
Fixpoint tagsOf (L : Combination) : list sort :=
  match L with Fk t L => (match t with Lf => SN | _ => SL end) :: tagsOf L | _ => [] end.
Definition sigOf (Sg : Combination) : list sort := match Sg with Sm L => tagsOf L | _ => [] end.
Definition holdsS (Sg A B : Combination) : Prop :=
  match Sg with Fk _ _ => UL A B | _ => forall xs, sorted (sigOf Sg) xs -> evL A xs = evL B xs end.
Definition holdsTsS (Sg T T2 : Combination) : Prop :=
  match Sg with Fk _ _ => forall xs, evLs T xs = evLs T2 xs | _ => forall xs, sorted (sigOf Sg) xs -> evLs T xs = evLs T2 xs end.

Fixpoint sorts_beq (a b : list sort) : bool :=
  match a, b with [], [] => true | x :: a, y :: b => sort_beq x y && sorts_beq a b | _, _ => false end.
Lemma sorts_beq_eq : forall a b, sorts_beq a b = true -> a = b.
Proof. induction a as [|x a IH]; intros [|y b] E; cbn in E; try discriminate; auto.
  apply andb_true_iff in E as [E1 E2]. apply sort_beq_eq in E1. subst. f_equal. apply IH, E2. Qed.
Definition instOK (T N M : Combination) : bool :=
  match soTs (sigOf M) T with Some sg => sorts_beq sg (sigOf N) | None => false end.
Definition numc (c N : Combination) : bool := match soT (sigOf N) c with Some SN => true | _ => false end.

(** Terms that do not read the first argument, under evL. *)
Fixpoint indLT (t : Combination) : bool :=
  match t with
  | Lf => true
  | Sm Lf => false
  | Sm (Sm n) => match n with Sm _ => true | _ => false end
  | Fk (Sm Lf) Lf => false
  | Fk (Fk H T) Lf => indLTs T
  | Fk (Fk _ _) (Sm _) => false
  | Fk (Fk _ _) (Fk _ _) => false
  | _ => true
  end
with indLTs (T : Combination) : bool := match T with Fk a T => indLT a && indLTs T | _ => true end.

Lemma indLT_ev_n : forall n t, csz t <= n ->
  (indLT t = true -> forall x y rest, evL t (x :: rest) = evL t (y :: rest)) /\
  (indLTs t = true -> forall x y rest, evLs t (x :: rest) = evLs t (y :: rest)).
Proof.
  induction n as [|n IH]; intros t Hs; [destruct t; cbn in Hs; lia|].
  destruct t as [|u|a b]; split; intros E x y rest; cbn [indLT indLTs] in E; try reflexivity.
  - destruct u as [|[|m|m1 m2]|u1 u2]; try discriminate; reflexivity.
  - destruct a as [|a1|H T]; [reflexivity| |].
    + destruct a1; destruct b; try discriminate; reflexivity.
    + destruct b as [|w|b1 b2]; try discriminate.
      rewrite !evL_cp. f_equal. apply (proj2 (IH T ltac:(cbn [csz] in Hs; lia))); exact E.
  - cbn [evLs]. apply andb_true_iff in E as [E1 E2].
    rewrite (proj1 (IH a ltac:(cbn [csz] in Hs; lia)) E1 x y rest), (proj2 (IH b ltac:(cbn [csz] in Hs; lia)) E2 x y rest).
    reflexivity.
Qed.
Lemma indLTs_ev : forall T x y rest, indLTs T = true -> evLs T (x :: rest) = evLs T (y :: rest).
Proof. intros T x y rest E. exact (proj2 (indLT_ev_n (csz T) T (le_n _)) E x y rest). Qed.

(** projections from i on, one per entry of L *)
Fixpoint prsLt (i L : Combination) : Combination :=
  match L with Fk _ L2 => Fk (Sm (Sm i)) (prsLt (Sm i) L2) | _ => Lf end.
Lemma prsLt_ev : forall L i pre rest, length pre = i -> length rest = length (tagsOf L) ->
  evLs (prsLt (tg i) L) (pre ++ rest) = rest.
Proof.
  induction L as [|L0 _|t _ L IH]; intros i pre rest Hp Hr; cbn [prsLt tagsOf length] in *;
    [destruct rest; [reflexivity|discriminate]|destruct rest; [reflexivity|discriminate]|].
  destruct rest as [|r rest]; [discriminate|]. cbn [evLs]. f_equal.
  - cbn [evL]. rewrite tg_natOf, app_nth2 by lia. replace (i - length pre) with 0 by lia. reflexivity.
  - replace (pre ++ r :: rest) with ((pre ++ [r]) ++ rest) by (rewrite <- app_assoc; reflexivity).
    change (Sm (tg i)) with (tg (S i)). apply IH; [rewrite length_app; cbn; lia|cbn in Hr; lia].
Qed.

Definition lrecT (G H : Combination) : Combination := Fk (Fk G H) (Fk Lf Lf).
Definition baseN (f G ps L : Combination) : Combination :=
  Fk (Fk (cpT f (Fk Lf (prsLt (tg 1) L))) (cpT G ps)) (Sm (Fk Lf L)).
Definition stepN (f H ps L : Combination) : Combination :=
  Fk (Fk (cpT f (Fk (cpT (Sm Lf) (Fk P0 Lf)) (prsLt (tg 1) L))) (cpT H (Fk P0 (Fk f ps)))) (Sm (Fk Lf L)).
Definition baseL (f G ps L : Combination) : Combination :=
  Fk (Fk (cpT f (Fk nilT (prsLt (tg 1) L))) (cpT G ps)) (Sm (Fk (Sm Lf) L)).
Definition stepL (f H ps L : Combination) : Combination :=
  Fk (Fk (cpT f (Fk (cpT consT (Fk P0 (Fk Pr1 Lf))) (prsLt (tg 2) L)))
         (cpT H (Fk P0 (Fk Pr1 (Fk (cpT f (Fk Pr1 (prsLt (tg 2) L))) (mapcpT ps (Fk Pr1 (prsLt (tg 2) L))))))))
     (Sm (Fk Lf (Fk (Sm Lf) L))).

Lemma sorted_cons_inv : forall s sig xs, sorted (s :: sig) xs -> exists v rs, xs = v :: rs /\ srt s v /\ sorted sig rs.
Proof. intros s sig xs H. inversion H; subst. eauto. Qed.
Lemma sorted_len' : forall sig xs, sorted sig xs -> length xs = length sig.
Proof. intros sig xs H; induction H; cbn; auto. Qed.

(** Induction on a number. *)
Lemma hS_indN : forall L f G H ps, indLTs ps = true ->
  holdsS (Sm (Fk Lf L)) (cpT f (Fk Lf (prsLt (tg 1) L))) (cpT G ps) ->
  holdsS (Sm (Fk Lf L)) (cpT f (Fk (cpT (Sm Lf) (Fk P0 Lf)) (prsLt (tg 1) L))) (cpT H (Fk P0 (Fk f ps))) ->
  holdsS (Sm (Fk Lf L)) f (cpT (rcT G H) (Fk P0 ps)).
Proof.
  intros L f G H ps Hi Hb Hst xs Sx. cbn [holdsS sigOf tagsOf] in *.
  destruct (sorted_cons_inv _ _ _ Sx) as [v [rs [-> [Nv Nr]]]].
  pose proof (sorted_len' _ _ Nr) as Lr.
  unfold cpT, rcT, P0 in *. rewrite evL_cp. change (evLs (Fk (Sm (Sm Lf)) ps) (v :: rs)) with (v :: evLs ps (v :: rs)).
  change (evL f (v :: rs) = rvL G H (evLs ps (v :: rs)) v).
  rewrite (indLTs_ev ps v Lv rs Hi). destruct (isnum_num v Nv) as [m ->]. clear Nv Sx.
  induction m as [|m IH].
  - pose proof (Hb (Lv :: rs) ltac:(constructor; [reflexivity|exact Nr])) as B.
    rewrite !evL_cp in B. cbn [evLs] in B. pose proof (prsLt_ev L 1 [Lv] rs eq_refl Lr) as PR; cbn [app] in PR; rewrite PR in B; clear PR. exact B.
  - pose proof (Hst (num m :: rs) ltac:(constructor; [apply num_isnum|exact Nr])) as St.
    rewrite !evL_cp in St. cbn [evLs] in St. pose proof (prsLt_ev L 1 [num m] rs eq_refl Lr) as PR; cbn [app] in PR; rewrite PR in St; clear PR.
    rewrite evL_cp in St. cbn [evLs evL hd natOf nth] in St.
    cbn [num]. change (evL f (Sv (num m) :: rs) = evL H (num m :: rvL G H (evLs ps (Lv :: rs)) (num m) :: evLs ps (Lv :: rs))).
    rewrite St, IH, (indLTs_ev ps (num m) Lv rs Hi). reflexivity.
Qed.

(** Induction on a list. *)
Lemma hS_indL : forall u L f G H ps, indLTs ps = true ->
  holdsS (Sm (Fk (Sm u) L)) (cpT f (Fk nilT (prsLt (tg 1) L))) (cpT G ps) ->
  holdsS (Sm (Fk Lf (Fk (Sm Lf) L)))
    (cpT f (Fk (cpT consT (Fk P0 (Fk Pr1 Lf))) (prsLt (tg 2) L)))
    (cpT H (Fk P0 (Fk Pr1 (Fk (cpT f (Fk Pr1 (prsLt (tg 2) L))) (mapcpT ps (Fk Pr1 (prsLt (tg 2) L))))))) ->
  holdsS (Sm (Fk (Sm u) L)) f (cpT (lrecT G H) (Fk P0 ps)).
Proof.
  intros u L f G H ps Hi Hb Hst xs Sx. cbn [holdsS sigOf tagsOf] in *.
  destruct (sorted_cons_inv _ _ _ Sx) as [v [rs [-> [Nv Nr]]]].
  pose proof (sorted_len' _ _ Nr) as Lr.
  unfold cpT, lrecT, P0 in *. rewrite evL_cp. change (evLs (Fk (Sm (Sm Lf)) ps) (v :: rs)) with (v :: evLs ps (v :: rs)).
  change (evL f (v :: rs) = lvL G H (evLs ps (v :: rs)) v).
  rewrite (indLTs_ev ps v Lv rs Hi). destruct (islst_lst v Nv) as [l ->]. clear Nv Sx.
  induction l as [|y l IH].
  - pose proof (Hb (Lv :: rs) ltac:(constructor; [reflexivity|exact Nr])) as B.
    rewrite !evL_cp in B. cbn [evLs] in B. pose proof (prsLt_ev L 1 [Lv] rs eq_refl Lr) as PR; cbn [app] in PR; rewrite PR in B; clear PR.
    cbn [evL] in B. exact B.
  - pose proof (Hst (num y :: lst l :: rs) ltac:(constructor; [apply num_isnum|constructor; [apply lst_islst|exact Nr]])) as St.
    rewrite !evL_cp in St. cbn [evLs] in St. rewrite !evL_cp in St. cbn [evLs] in St.
    rewrite mapcpT_evL in St. cbn [evLs] in St.
    pose proof (prsLt_ev L 2 [num y; lst l] rs eq_refl Lr) as PR; cbn [app] in PR; rewrite PR in St; clear PR.
    unfold consT, Pr1 in St. cbn [evL hd natOf nth] in St.
    cbn [lst]. change (evL f (Fv (num y) (lst l) :: rs) =
      evL H (num y :: lst l :: lvL G H (evLs ps (Lv :: rs)) (lst l) :: evLs ps (Lv :: rs))).
    rewrite St, IH, (indLTs_ev ps (lst l) Lv rs Hi). reflexivity.
Qed.

Fixpoint chkL (C : Combination) : option Combination :=
  match C with
  | Fk tag P =>
    match tag with
    | Lf => match P with Fk A N => Some (Fk (Fk A A) N) | _ => None end
    | Sm t1 =>
      match t1 with
      | Lf => match chkL P with Some (Fk (Fk A B) N) => Some (Fk (Fk B A) N) | _ => None end
      | Sm t2 =>
        match t2 with
        | Lf => match P with Fk A N => match lawL A with Some B => Some (Fk (Fk A B) N) | None => None end | _ => None end
        | Sm t3 =>
          match t3 with
          | Lf =>
            match P with
            | Fk C1 C2 =>
              match chkL C1 with
              | Some (Fk (Fk A B) N) =>
                match chkL C2 with
                | Some (Fk (Fk B2 D) N2) => if ceqT (Fk B N) (Fk B2 N2) then Some (Fk (Fk A D) N) else None
                | _ => None end
              | _ => None end
            | _ => None end
          | Sm t4 =>
            match t4 with
            | Lf =>
              match P with
              | Fk H CN => match CN with
                           | Fk Cs N => match chksL Cs N with Some (Fk T T2) => Some (Fk (Fk (cpT H T) (cpT H T2)) N) | _ => None end
                           | _ => None end
              | _ => None end
            | Sm t5 =>
              match t5 with
              | Lf =>
                match P with
                | Fk C1 T => match chkL C1 with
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
                            match chkL Cb with
                            | Some Sb =>
                              match Sb with
                              | Fk _ Sg =>
                                match Sg with
                                | Sm SL0 =>
                                  match SL0 with
                                  | Fk tg0 L =>
                                    match tg0 with
                                    | Lf =>
                                      match chkL Cs with
                                      | Some Ss =>
                                        if indLTs ps && ceqT Sb (baseN f G ps L) && ceqT Ss (stepN f H ps L)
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
                    | Fk C1 N2 => match chkL C1 with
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
                          match chkL C1 with
                          | Some (Fk (Fk A B) N) =>
                            match N with
                            | Fk _ _ => None
                            | _ => match M with
                                   | Fk _ _ => None
                                   | _ => if instOK T N M then Some (Fk (Fk (cpT A T) (cpT B T)) M) else None end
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
                                          match chkL C0 with
                                          | Some (Fk S0 N) =>
                                            match N with
                                            | Fk _ _ => None
                                            | _ =>
                                              match chkL C1 with
                                              | Some S1 =>
                                                if numc c N && ceqT S0 (Fk (cpT G (replTs c ps)) (replT c B))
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
                                  match chkL Cb with
                                  | Some Sb =>
                                    match Sb with
                                    | Fk _ Sg =>
                                      match Sg with
                                      | Sm SL0 =>
                                        match SL0 with
                                        | Fk tg0 L =>
                                          match tg0 with
                                          | Sm _ =>
                                            match chkL Cs with
                                            | Some Ss =>
                                              if indLTs ps && ceqT Sb (baseL f G ps L) && ceqT Ss (stepL f H ps L)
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
                      | _ => None end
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
with chksL (Cs N : Combination) : option Combination :=
  match Cs with
  | Lf => Some (Fk Lf Lf)
  | Fk C1 Cs1 =>
    match chkL C1 with
    | Some (Fk (Fk A B) N1) =>
      match chksL Cs1 N with
      | Some (Fk T T2) => if ceqT N1 N then Some (Fk (Fk A T) (Fk B T2)) else None
      | _ => None end
    | _ => None end
  | _ => None
  end.




(** ** Soundness of the rules *)
Lemma hS_refl : forall N A, holdsS N A A. Proof. intros [| |] A; cbn [holdsS]; unfold UL; intros; reflexivity. Qed.
Lemma hS_sym : forall N A B, holdsS N A B -> holdsS N B A.
Proof. intros [| |] A B H; cbn [holdsS holdsTsS] in *; unfold UL in *; intros xs; try (intros S; symmetry; apply H; exact S); symmetry; apply H. Qed.
Lemma hS_trans : forall N A B D, holdsS N A B -> holdsS N B D -> holdsS N A D.
Proof. intros [| |] A B D H1 H2; cbn [holdsS holdsTsS] in *; unfold UL in *; intros xs; try (intros S; rewrite (H1 xs S); apply H2, S); rewrite (H1 xs); apply H2. Qed.
Lemma hS_law : forall N A B, lawL A = Some B -> holdsS N A B.
Proof. intros [| |] A B E; cbn [holdsS]; unfold UL; intros xs; try intros _; symmetry; exact (lawL_ev A B E xs). Qed.
Lemma hS_congT : forall N H T T2, holdsTsS N T T2 -> holdsS N (cpT H T) (cpT H T2).
Proof. intros [| |] H T T2 U; cbn [holdsS holdsTsS] in *; unfold UL in *; unfold cpT; intros xs; try intros S; rewrite !evL_cp;
  [rewrite (U xs S)|rewrite (U xs S)|rewrite (U xs)]; reflexivity. Qed.
Lemma hS_congH : forall a b H H2 T, holdsS (Fk a b) H H2 -> holdsS (Fk a b) (cpT H T) (cpT H2 T).
Proof. intros a b H H2 T U xs. cbn [holdsS] in U; unfold UL in *. unfold cpT. rewrite !evL_cp. apply U. Qed.
Lemma hS_weaken : forall a b N A B, holdsS (Fk a b) A B -> holdsS N A B.
Proof. intros a b [| |] A B U; cbn [holdsS holdsTsS] in *; unfold UL in *; intros xs; try intros _; apply U. Qed.
Lemma hTsS_nil : forall N, holdsTsS N Lf Lf. Proof. intros [| |]; cbn [holdsTsS]; intros xs; try intros _; reflexivity. Qed.
Lemma hTsS_cons : forall N A B T T2, holdsS N A B -> holdsTsS N T T2 -> holdsTsS N (Fk A T) (Fk B T2).
Proof. intros [| |] A B T T2 U Us; cbn [holdsS holdsTsS] in *; unfold UL in *; intros xs; try intros S; cbn [evLs];
  [rewrite (U xs S), (Us xs S)|rewrite (U xs S), (Us xs S)|rewrite (U xs), (Us xs)]; reflexivity. Qed.

Lemma hS_inst : forall N M A B T, instOK T N M = true ->
  match N with Fk _ _ => False | _ => True end -> match M with Fk _ _ => False | _ => True end ->
  holdsS N A B -> holdsS M (cpT A T) (cpT B T).
Proof.
  intros N M A B T E HN HM U.
  assert (U' : forall xs, sorted (sigOf N) xs -> evL A xs = evL B xs) by (destruct N; [exact U|exact U|contradiction]).
  unfold instOK in E. destruct (soTs (sigOf M) T) as [sg|] eqn:Es; [|discriminate]. apply sorts_beq_eq in E. subst sg.
  assert (G : forall xs, sorted (sigOf M) xs -> evL (cpT A T) xs = evL (cpT B T) xs).
  { intros xs Sx. unfold cpT. rewrite !evL_cp. apply U'. exact (sos_ok T _ _ xs Es Sx). }
  destruct M; [exact G|exact G|contradiction].
Qed.

Lemma replTL_ev_n : forall n t, csz t <= n -> forall c xs, evL c xs = Lv ->
  evL (replT c t) xs = evL t xs /\ evLs (replTs c t) xs = evLs t xs.
Proof.
  induction n as [|n IH]; intros t Hs c xs Hc; [destruct t; cbn in Hs; lia|].
  split.
  - destruct t as [|u|a b]; cbn [replT]; destruct (ceqT _ c) eqn:E;
      try (apply ceqT_true in E; subst; rewrite Hc; reflexivity); try reflexivity.
    destruct a as [|a1|H T]; try reflexivity. destruct b as [|w|b1 b2]; try reflexivity.
    cbn [csz] in Hs. cbv beta iota. rewrite !evL_cp.
    rewrite (proj2 (IH T ltac:(lia) c xs Hc)). reflexivity.
  - destruct t as [|u|a b]; cbn [replTs evLs]; try reflexivity. cbn [csz] in Hs.
    rewrite (proj1 (IH a ltac:(lia) c xs Hc)), (proj2 (IH b ltac:(lia) c xs Hc)). reflexivity.
Qed.

Lemma hS_cases : forall N G H w c ps B, numc c N = true ->
  match N with Fk _ _ => False | _ => True end ->
  holdsS N (cpT G (replTs c ps)) (replT c B) ->
  holdsS N (cpT H (Fk (pcT c) (Fk (cpT (Fk (Fk G H) (Sm w)) (Fk (pcT c) ps)) ps))) B ->
  holdsS N (cpT (Fk (Fk G H) (Sm w)) (Fk c ps)) B.
Proof.
  intros N G H w c ps B Nc HN U0 U1.
  assert (G0 : forall xs, sorted (sigOf N) xs -> evL (cpT G (replTs c ps)) xs = evL (replT c B) xs)
    by (destruct N; [exact U0|exact U0|contradiction]).
  assert (G1 : forall xs, sorted (sigOf N) xs ->
     evL (cpT H (Fk (pcT c) (Fk (cpT (Fk (Fk G H) (Sm w)) (Fk (pcT c) ps)) ps))) xs = evL B xs)
    by (destruct N; [exact U1|exact U1|contradiction]).
  unfold numc in Nc. destruct (soT (sigOf N) c) as [[|]|] eqn:Es; try discriminate.
  assert (Gl : forall xs, sorted (sigOf N) xs -> evL (cpT (Fk (Fk G H) (Sm w)) (Fk c ps)) xs = evL B xs).
  { intros xs Sx. pose proof (so_ok c _ _ xs Es Sx) as Ncv. cbn [srt] in Ncv.
    destruct (isnum_num _ Ncv) as [[|m] Ec].
    - pose proof (G0 xs Sx) as E0. unfold cpT in *. rewrite evL_cp in *.
      rewrite (proj2 (replTL_ev_n (csz ps) ps (le_n _) c xs Ec)) in E0.
      rewrite (proj1 (replTL_ev_n (csz B) B (le_n _) c xs Ec)) in E0.
      cbn [evLs]. rewrite Ec. cbn [num]. rewrite evL_rc. exact E0.
    - pose proof (G1 xs Sx) as E1.
      assert (Ep : evL (pcT c) xs = num m)
        by (unfold pcT, cpT, predT, rcT; rewrite evL_cp; cbn [evLs]; rewrite Ec; reflexivity).
      unfold cpT in E1. rewrite evL_cp in E1. cbn [evLs] in E1. rewrite evL_cp in E1. cbn [evLs] in E1.
      rewrite Ep in E1. rewrite evL_rc in E1.
      unfold cpT. rewrite evL_cp. cbn [evLs]. rewrite Ec. rewrite evL_rc. cbn [rvL]. exact E1. }
  destruct N; [exact Gl|exact Gl|contradiction].
Qed.

Lemma chkL_sound_n : forall n C, csz C <= n ->
  (forall S, chkL C = Some S -> exists A B N, S = Fk (Fk A B) N /\ holdsS N A B) /\
  (forall N S, chksL C N = Some S -> exists T T2, S = Fk T T2 /\ holdsTsS N T T2).
Proof.
  induction n as [|n IH]; intros C Hs; [destruct C; cbn in Hs; lia|].
  split; [intros S E|intros N0 S E]; destruct C as [|C0|C1 C2]; cbn [chkL chksL] in E; try discriminate;
  repeat match type of E with
  | context [match ?x with _ => _ end] => let V := fresh "V" in destruct x eqn:V; try discriminate E
  | context [if ?x then _ else _] => let V := fresh "V" in destruct x eqn:V; try discriminate E
  end;
  injection E as <-;
  repeat match goal with
  | V : _ && _ = true |- _ => apply andb_true_iff in V as [? ?]
  | V : ceqT ?a ?b = true |- _ => apply ceqT_true in V; unfold baseN, stepN, baseL, stepL in V; first [injection V as; subst | subst]
  | V : chkL ?D = Some _ |- _ =>
      let K := fresh "K" in let U := fresh "U" in
      destruct (proj1 (IH D ltac:(cbn [csz] in Hs; lia)) _ V) as [? [? [? [K U]]]]; injection K as; subst; clear V
  | V : chksL ?D ?M = Some _ |- _ =>
      let K := fresh "K" in let U := fresh "U" in
      destruct (proj2 (IH D ltac:(cbn [csz] in Hs; lia)) _ _ V) as [? [? [K U]]]; injection K as; subst; clear V
  end.
  all: try (do 3 eexists; split; [reflexivity|]); try (do 2 eexists; split; [reflexivity|]).
  all: first [ apply hS_refl | apply hS_sym; assumption | apply hS_law; assumption
             | eapply hS_trans; eassumption | apply hS_congT; assumption | apply hS_congH; assumption
             | eapply hS_weaken; eassumption | apply hS_indN; assumption | apply hS_indL; assumption
             | eapply hS_inst; [eassumption|exact I|exact I|eassumption]
             | eapply hS_cases; [eassumption|exact I|eassumption|eassumption]
             | apply hTsS_nil | apply hTsS_cons; assumption ].
Qed.

Theorem chkL_sound : forall C A B N, chkL C = Some (Fk (Fk A B) N) -> holdsS N A B.
Proof.
  intros C A B N E. destruct (proj1 (chkL_sound_n (csz C) C (le_n _)) _ E) as [A' [B' [N' [K U]]]].
  injection K as -> -> ->. exact U.
Qed.
Print Assumptions chkL_sound.
