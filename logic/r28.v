(** * r28 (2026-12-03): L1 -- the prover on terms with lists.
    Values are trees: a number n is n stems on a leaf, a list is a right
    spine of forks whose left branches are numbers.  Terms add to the
    mu-recursive forms nil, cons and list recursion
      Lr g h ([] :: ps) = g ps
      Lr g h ((y :: ys) :: ps) = h (y :: ys :: Lr g h (ys :: ps) :: ps).
    Evaluation is total on all trees, so the laws of both recursions hold
    at every argument list.  Sorts (number, list) matter only for
    induction and for lemmas: a goal at a signature of sorts is an equation
    at every argument list of those sorts.  Rules: normalisation by laws
    and lemmas, induction on a first argument that is a number or a list,
    a guessed recursion, and congruence. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

(** ** Values and sorts *)
Inductive tr : Type := Lv : tr | Sv : tr -> tr | Fv : tr -> tr -> tr.
Fixpoint num (n : nat) : tr := match n with 0 => Lv | S m => Sv (num m) end.
Fixpoint lst (l : list nat) : tr := match l with [] => Lv | y :: l => Fv (num y) (lst l) end.

Inductive sort : Type := SN | SL.
Definition sort_beq (a b : sort) : bool := match a, b with SN, SN | SL, SL => true | _, _ => false end.
Lemma sort_beq_eq : forall a b, sort_beq a b = true -> a = b. Proof. intros [] []; cbn; congruence. Qed.

Fixpoint isnum (v : tr) : bool := match v with Lv => true | Sv u => isnum u | Fv _ _ => false end.
Fixpoint islst (v : tr) : bool := match v with Lv => true | Fv a b => isnum a && islst b | Sv _ => false end.
Definition srt (s : sort) (v : tr) : Prop := match s with SN => isnum v = true | SL => islst v = true end.
Definition sorted (sig : list sort) (xs : list tr) : Prop := Forall2 srt sig xs.

Lemma isnum_num : forall v, isnum v = true -> exists n, v = num n.
Proof. induction v as [|u IH|a _ b _]; cbn; intros H; [exists 0; reflexivity|destruct (IH H) as [n ->]; exists (S n); reflexivity|discriminate]. Qed.
Lemma num_isnum : forall n, isnum (num n) = true. Proof. induction n; cbn; auto. Qed.
Lemma islst_lst : forall v, islst v = true -> exists l, v = lst l.
Proof.
  induction v as [|u _|a _ b IH]; cbn; intros H; [exists []; reflexivity|discriminate|].
  apply andb_true_iff in H as [Ha Hb]. destruct (isnum_num a Ha) as [y ->]. destruct (IH Hb) as [l ->]. exists (y :: l). reflexivity.
Qed.
Lemma lst_islst : forall l, islst (lst l) = true. Proof. induction l; cbn; [reflexivity|]. rewrite num_isnum. auto. Qed.

(** ** Terms *)
Inductive tm : Type :=
| Zr : tm | Sc : tm | Pr : nat -> tm | Cp : tm -> tms -> tm | Rc : tm -> tm -> tm
| Nl : tm | Cn : tm | Lr : tm -> tm -> tm
with tms : Type := Tn : tms | Tc : tm -> tms -> tms.
Scheme tm_ind2 := Induction for tm Sort Prop with tms_ind2 := Induction for tms Sort Prop.
Combined Scheme tm_mut from tm_ind2, tms_ind2.
Definition T1 (x : tm) : tms := Tc x Tn.
Definition T2 (x y : tm) : tms := Tc x (Tc y Tn).

Fixpoint ev (t : tm) (xs : list tr) : tr :=
  match t with
  | Zr => Lv
  | Sc => Sv (hd Lv xs)
  | Pr i => nth i xs Lv
  | Cp h gs => ev h (evs gs xs)
  | Rc g h => (fix r (v : tr) : tr := match v with Sv u => ev h (u :: r u :: tl xs) | _ => ev g (tl xs) end) (hd Lv xs)
  | Nl => Lv
  | Cn => Fv (nth 0 xs Lv) (nth 1 xs Lv)
  | Lr g h => (fix r (v : tr) : tr := match v with Fv a b => ev h (a :: b :: r b :: tl xs) | _ => ev g (tl xs) end) (hd Lv xs)
  end
with evs (ts : tms) (xs : list tr) : list tr :=
  match ts with Tn => [] | Tc t ts => ev t xs :: evs ts xs end.

Definition rv (g h : tm) (ps : list tr) : tr -> tr :=
  fix r (v : tr) : tr := match v with Sv u => ev h (u :: r u :: ps) | _ => ev g ps end.
Definition lv (g h : tm) (ps : list tr) : tr -> tr :=
  fix r (v : tr) : tr := match v with Fv a b => ev h (a :: b :: r b :: ps) | _ => ev g ps end.
Lemma ev_Rc : forall g h v ps, ev (Rc g h) (v :: ps) = rv g h ps v. Proof. reflexivity. Qed.
Lemma ev_Lr : forall g h v ps, ev (Lr g h) (v :: ps) = lv g h ps v. Proof. reflexivity. Qed.

Fixpoint tm_beq (a b : tm) : bool :=
  match a, b with
  | Zr, Zr | Sc, Sc | Nl, Nl | Cn, Cn => true
  | Pr i, Pr j => Nat.eqb i j
  | Cp h gs, Cp h' gs' => tm_beq h h' && tms_beq gs gs'
  | Rc g h, Rc g' h' | Lr g h, Lr g' h' => tm_beq g g' && tm_beq h h'
  | _, _ => false
  end
with tms_beq (a b : tms) : bool :=
  match a, b with Tn, Tn => true | Tc t ts, Tc t' ts' => tm_beq t t' && tms_beq ts ts' | _, _ => false end.
Lemma beq_eq : (forall a b, tm_beq a b = true -> a = b) /\ (forall a b, tms_beq a b = true -> a = b).
Proof.
  split; [apply (tm_ind2 (fun a => forall b, tm_beq a b = true -> a = b) (fun a => forall b, tms_beq a b = true -> a = b))
         |apply (tms_ind2 (fun a => forall b, tm_beq a b = true -> a = b) (fun a => forall b, tms_beq a b = true -> a = b))];
  intros; destruct b; cbn in *; try discriminate; try reflexivity;
  repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end;
  try (apply Nat.eqb_eq in H; subst; reflexivity); f_equal; auto.
Qed.

(** ** Sorts of terms: a term of sort s at signature sig gives a value of sort s
    at every argument list of sorts sig. *)
Fixpoint so (sig : list sort) (t : tm) : option sort :=
  match t with
  | Zr => Some SN
  | Sc => match sig with SN :: _ => Some SN | _ => None end
  | Pr i => nth_error sig i
  | Cp h gs => match sos sig gs with Some sg => so sg h | None => None end
  | Rc g h => match sig with
              | SN :: ps => match so ps g with
                            | Some R => match so (SN :: R :: ps) h with Some R' => if sort_beq R R' then Some R else None | None => None end
                            | None => None end
              | _ => None end
  | Nl => Some SL
  | Cn => match sig with SN :: SL :: _ => Some SL | _ => None end
  | Lr g h => match sig with
              | SL :: ps => match so ps g with
                            | Some R => match so (SN :: SL :: R :: ps) h with Some R' => if sort_beq R R' then Some R else None | None => None end
                            | None => None end
              | _ => None end
  end
with sos (sig : list sort) (ts : tms) : option (list sort) :=
  match ts with
  | Tn => Some []
  | Tc t ts => match so sig t, sos sig ts with Some s, Some sg => Some (s :: sg) | _, _ => None end
  end.

Lemma sorted_nth : forall sig xs i s, sorted sig xs -> nth_error sig i = Some s -> srt s (nth i xs Lv).
Proof.
  intros sig xs i s H; revert i; induction H as [|s0 x sig xs Hx H IH]; intros [|i] E; cbn in *; try discriminate.
  - injection E as <-. exact Hx.
  - apply IH, E.
Qed.

Lemma so_ok : (forall t sig s xs, so sig t = Some s -> sorted sig xs -> srt s (ev t xs)) /\
              (forall ts sig sg xs, sos sig ts = Some sg -> sorted sig xs -> sorted sg (evs ts xs)).
Proof.
  apply (tm_mut (fun t => forall sig s xs, so sig t = Some s -> sorted sig xs -> srt s (ev t xs))
                 (fun ts => forall sig sg xs, sos sig ts = Some sg -> sorted sig xs -> sorted sg (evs ts xs))).
  - intros sig s xs E _. injection E as <-. reflexivity.
  - intros sig s xs E H. destruct sig as [|[|] sig]; try discriminate. injection E as <-.
    inversion H; subst. cbn. exact H2.
  - intros i sig s xs E H. exact (sorted_nth sig xs i s H E).
  - intros h IHh gs IHgs sig s xs E H. cbn in E. destruct (sos sig gs) as [sg|] eqn:Eg; [|discriminate].
    exact (IHh sg s _ E (IHgs sig sg xs Eg H)).
  - intros g IHg h IHh sig s xs E H. cbn in E. destruct sig as [|[|] ps]; try discriminate.
    destruct (so ps g) as [R|] eqn:Eg; [|discriminate].
    destruct (so (SN :: R :: ps) h) as [R'|] eqn:Eh; [|discriminate].
    destruct (sort_beq R R') eqn:ER; [|discriminate]. apply sort_beq_eq in ER. subst R'. injection E as <-.
    inversion H as [|s0 v sig0 ps' Hv Hps]; subst. cbn [hd tl]. change (srt R (rv g h ps' v)).
    destruct (isnum_num v Hv) as [n ->]. clear Hv H. induction n as [|m IH].
    + exact (IHg ps R ps' Eg Hps).
    + cbn [num rv]. apply (IHh (SN :: R :: ps) R _ Eh). constructor; [apply num_isnum|constructor; [exact IH|exact Hps]].
  - intros sig s xs E _. injection E as <-. reflexivity.
  - intros sig s xs E H. destruct sig as [|[|] [|[|] sig]]; try discriminate. injection E as <-.
    inversion H as [|s0 x0 sig0 xs0 H0 H1]; subst. inversion H1 as [|s1 x1 sig1 xs1 H2 H3]; subst.
    cbn. rewrite H0. exact H2.
  - intros g IHg h IHh sig s xs E H. cbn in E. destruct sig as [|[|] ps]; try discriminate.
    destruct (so ps g) as [R|] eqn:Eg; [|discriminate].
    destruct (so (SN :: SL :: R :: ps) h) as [R'|] eqn:Eh; [|discriminate].
    destruct (sort_beq R R') eqn:ER; [|discriminate]. apply sort_beq_eq in ER. subst R'. injection E as <-.
    inversion H as [|s0 v sig0 ps' Hv Hps]; subst. cbn [hd tl]. change (srt R (lv g h ps' v)).
    destruct (islst_lst v Hv) as [l ->]. clear Hv H. induction l as [|y l IH].
    + exact (IHg ps R ps' Eg Hps).
    + cbn [lst lv]. apply (IHh (SN :: SL :: R :: ps) R _ Eh).
      constructor; [apply num_isnum|constructor; [apply lst_islst|constructor; [exact IH|exact Hps]]].
  - intros sig sg xs E _. injection E as <-. constructor.
  - intros t IHt ts IHts sig sg xs E H. cbn in E.
    destruct (so sig t) as [s|] eqn:Et; [|discriminate]. destruct (sos sig ts) as [sg'|] eqn:Ets; [|discriminate].
    injection E as <-. constructor; [exact (IHt sig s xs Et H)|exact (IHts sig sg' xs Ets H)].
Qed.

(** ** Laws, at every argument list *)
Fixpoint nth_t (i : nat) (gs : tms) : tm :=
  match gs, i with Tn, _ => Zr | Tc g _, 0 => g | Tc _ gs, S i => nth_t i gs end.
Fixpoint map_cp (gs fs : tms) : tms :=
  match gs with Tn => Tn | Tc g gs => Tc (Cp g fs) (map_cp gs fs) end.
Lemma nth_t_ev : forall i gs xs, ev (nth_t i gs) xs = nth i (evs gs xs) Lv.
Proof. induction i; destruct gs; cbn; auto. Qed.
Lemma map_cp_ev : forall gs fs xs, evs (map_cp gs fs) xs = evs gs (evs fs xs).
Proof. induction gs; intros; cbn; f_equal; auto. Qed.

Definition law (t : tm) : option tm :=
  match t with
  | Cp (Pr i) gs => Some (nth_t i gs)
  | Cp (Cp h gs) fs => Some (Cp h (map_cp gs fs))
  | Cp Zr _ => Some Zr
  | Cp Nl _ => Some Nl
  | Cp (Rc g h) (Tc Zr gs) => Some (Cp g gs)
  | Cp (Rc g h) (Tc (Cp Sc (Tc a Tn)) gs) => Some (Cp h (Tc a (Tc (Cp (Rc g h) (Tc a gs)) gs)))
  | Cp (Lr g h) (Tc Nl gs) => Some (Cp g gs)
  | Cp (Lr g h) (Tc (Cp Cn (Tc a (Tc b Tn))) gs) => Some (Cp h (Tc a (Tc b (Tc (Cp (Lr g h) (Tc b gs)) gs))))
  | _ => None
  end.

Lemma law_ev : forall t t' xs, law t = Some t' -> ev t' xs = ev t xs.
Proof.
  intros t t' xs H. destruct t as [| | |h gs| | | |]; try discriminate.
  destruct h as [| |i|h0 gs0|g h| | |g h]; cbn in H; try discriminate.
  - injection H as <-. reflexivity.
  - injection H as <-. cbn. apply nth_t_ev.
  - injection H as <-. cbn. rewrite map_cp_ev. reflexivity.
  - destruct gs as [|z gs]; try discriminate. destruct z as [| | |c cs| | | |]; try discriminate.
    + injection H as <-. reflexivity.
    + destruct c; try discriminate. destruct cs as [|a [|]]; try discriminate. injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
  - destruct gs as [|z gs]; try discriminate. destruct z as [| | |c cs| | | |]; try discriminate.
    + destruct c; try discriminate. destruct cs as [|a [|b [|]]]; try discriminate. injection H as <-. reflexivity.
    + injection H as <-. reflexivity.
Qed.

(** ** Lemmas as rewrites, at a signature *)
Fixpoint subst (s : tms) (t : tm) : tm :=
  match t with
  | Zr => Zr | Nl => Nl
  | Sc => Cp Sc s | Cn => Cp Cn s
  | Pr i => nth_t i s
  | Cp h gs => Cp h (substs s gs)
  | Rc g h => Cp (Rc g h) s | Lr g h => Cp (Lr g h) s
  end
with substs (s : tms) (ts : tms) : tms :=
  match ts with Tn => Tn | Tc t ts => Tc (subst s t) (substs s ts) end.

Lemma subst_ev : (forall t s xs, ev (subst s t) xs = ev t (evs s xs)) /\
                 (forall ts s xs, evs (substs s ts) xs = evs ts (evs s xs)).
Proof.
  apply (tm_mut (fun t => forall s xs, ev (subst s t) xs = ev t (evs s xs))
                 (fun ts => forall s xs, evs (substs s ts) xs = evs ts (evs s xs)));
  intros; cbn [subst substs ev evs]; try reflexivity.
  all: try apply nth_t_ev.
  all: try (rewrite H0; reflexivity).
  all: rewrite H, H0; reflexivity.
Qed.

Fixpoint tms_len (s : tms) : nat := match s with Tn => 0 | Tc _ s => S (tms_len s) end.

Definition asg := nat -> option tm.
Definition upd (m : asg) (i : nat) (t : tm) : asg := fun j => if Nat.eqb j i then Some t else m j.
Fixpoint pmatch (p t : tm) (m : asg) : option asg :=
  match p with
  | Pr i => match m i with Some u => if tm_beq u t then Some m else None | None => Some (upd m i t) end
  | Zr => match t with Zr => Some m | _ => None end
  | Nl => match t with Nl => Some m | _ => None end
  | Cp h gs => match t with Cp h' gs' => if tm_beq h h' then pmatchs gs gs' m else None | _ => None end
  | _ => None
  end
with pmatchs (ps ts : tms) (m : asg) : option asg :=
  match ps, ts with
  | Tn, Tn => Some m
  | Tc p ps, Tc t ts => match pmatch p t m with Some m' => pmatchs ps ts m' | None => None end
  | _, _ => None
  end.
Definition ext (m m' : asg) : Prop := forall i u, m i = Some u -> m' i = Some u.
Fixpoint fill (m : asg) (i k : nat) : tms :=
  match k with 0 => Tn | S k => Tc (match m i with Some u => u | None => Zr end) (fill m (S i) k) end.
Lemma fill_nth : forall k m i j u, j < k -> m (i + j) = Some u -> nth_t j (fill m i k) = u.
Proof.
  induction k as [|k IH]; intros m i j u Hj Hm; [lia|]. destruct j as [|j]; cbn.
  - rewrite Nat.add_0_r in Hm. rewrite Hm. reflexivity.
  - apply IH; [lia|]. rewrite <- Hm. f_equal. lia.
Qed.
Fixpoint vars_lt (n : nat) (p : tm) : bool :=
  match p with Pr i => Nat.ltb i n | Zr | Nl => true | Cp _ gs => vars_lts n gs | _ => false end
with vars_lts (n : nat) (ps : tms) : bool :=
  match ps with Tn => true | Tc p ps => vars_lt n p && vars_lts n ps end.
Definition agrees (n : nat) (s : tms) (m : asg) : Prop := forall i u, m i = Some u -> i < n -> nth_t i s = u.

Lemma pmatch_ok :
  (forall p t m m', pmatch p t m = Some m' -> ext m m' /\ forall n s, agrees n s m' -> vars_lt n p = true -> subst s p = t) /\
  (forall ps ts m m', pmatchs ps ts m = Some m' -> ext m m' /\ forall n s, agrees n s m' -> vars_lts n ps = true -> substs s ps = ts).
Proof.
  apply (tm_mut (fun p => forall t m m', pmatch p t m = Some m' -> ext m m' /\ forall n s, agrees n s m' -> vars_lt n p = true -> subst s p = t)
                 (fun ps => forall ts m m', pmatchs ps ts m = Some m' -> ext m m' /\ forall n s, agrees n s m' -> vars_lts n ps = true -> substs s ps = ts));
  cbn [pmatch pmatchs subst substs vars_lt vars_lts].
  (* Zr *)
  - intros t m m' H; destruct t; try discriminate; injection H as <-; split; [intros i u Hu; exact Hu|intros; reflexivity].
  (* Sc *)
  - intros; discriminate.
  (* Pr *)
  - intros i t m m' H; destruct (m i) as [u|] eqn:Em.
    + destruct (tm_beq u t) eqn:Eb; [|discriminate]; injection H as <-; apply (proj1 beq_eq) in Eb; subst u.
      split; [intros j v Hv; exact Hv|intros n s Ha Hl; apply Ha; [exact Em|apply Nat.ltb_lt, Hl]].
    + injection H as <-; split.
      * intros j v Hv; unfold upd; destruct (Nat.eqb j i) eqn:Ej; [apply Nat.eqb_eq in Ej; subst; congruence|exact Hv].
      * intros n s Ha Hl; apply Ha; [unfold upd; rewrite Nat.eqb_refl; reflexivity|apply Nat.ltb_lt, Hl].
  (* Cp *)
  - intros h IHh gs IHgs t m m' H; destruct t as [| | |h' gs'| | | |]; try discriminate.
    destruct (tm_beq h h') eqn:Eh; [|discriminate]; apply (proj1 beq_eq) in Eh; subst h'.
    destruct (IHgs gs' m m' H) as [He Hs]; split; [exact He|intros n s Ha Hl; f_equal; apply (Hs n s Ha Hl)].
  (* Rc *)
  - intros; discriminate.
  (* Nl *)
  - intros t m m' H; destruct t; try discriminate; injection H as <-; split; [intros i u Hu; exact Hu|intros; reflexivity].
  (* Cn, Lr *)
  - intros; discriminate.
  - intros; discriminate.
  (* Tn *)
  - intros ts m m' H; destruct ts; try discriminate; injection H as <-; split; [intros i u Hu; exact Hu|intros; reflexivity].
  (* Tc *)
  - intros p IHp ps IHps ts m m' H; destruct ts as [|t ts]; try discriminate.
    destruct (pmatch p t m) as [m1|] eqn:E1; [|discriminate].
    destruct (IHp t m m1 E1) as [He1 Hs1]; destruct (IHps ts m1 m' H) as [He2 Hs2].
    split; [intros i u Hu; apply He2, He1, Hu|].
    intros n s Ha Hl; apply andb_true_iff in Hl as [Hl1 Hl2]; f_equal;
    [apply (Hs1 n s); [intros i u Hu Hi; apply Ha; [apply He2, Hu|exact Hi]|exact Hl1]|apply (Hs2 n s Ha Hl2)].
Qed.

Definition Un (sig : list sort) (f g : tm) : Prop := forall xs, sorted sig xs -> ev f xs = ev g xs.

Record lem := mkL { lsig : list sort; lhs : tm; rhs : tm }.
Definition valid (L : lem) : Prop := Un (lsig L) (lhs L) (rhs L).

Fixpoint sorts_eq (a b : list sort) : bool :=
  match a, b with [], [] => true | x :: a, y :: b => sort_beq x y && sorts_eq a b | _, _ => false end.
Lemma sorts_eq_eq : forall a b, sorts_eq a b = true -> a = b.
Proof. induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as [H1 H2]. apply sort_beq_eq in H1. subst. f_equal. apply IH, H2. Qed.

(** A lemma rewrites an instance only when the substituted terms have the lemma's sorts. *)
Definition rw1 (sig : list sort) (L : lem) (t : tm) : option tm :=
  let n := length (lsig L) in
  if vars_lt n (lhs L) then
    match pmatch (lhs L) t (fun _ => None) with
    | Some m => let s := fill m 0 n in
                match sos sig s with
                | Some sg => if sorts_eq sg (lsig L) then Some (subst s (rhs L)) else None
                | None => None end
    | None => None
    end
  else None.

Lemma rw1_ev : forall sig L t t' xs, valid L -> sorted sig xs -> rw1 sig L t = Some t' -> ev t' xs = ev t xs.
Proof.
  intros sig L t t' xs HL Hx H. unfold rw1 in H. destruct (vars_lt (length (lsig L)) (lhs L)) eqn:Ev; [|discriminate].
  destruct (pmatch (lhs L) t (fun _ => None)) as [m|] eqn:Em; [|discriminate].
  set (s := fill m 0 (length (lsig L))) in *.
  destruct (sos sig s) as [sg|] eqn:Es; [|discriminate].
  destruct (sorts_eq sg (lsig L)) eqn:Eq; [|discriminate]. apply sorts_eq_eq in Eq. subst sg. injection H as <-.
  destruct (proj1 pmatch_ok _ _ _ _ Em) as [_ Hs].
  assert (Et : subst s (lhs L) = t).
  { apply (Hs (length (lsig L)) s); [|exact Ev]. intros i u Hu Hi. unfold s. apply (fill_nth _ m 0 i u Hi). exact Hu. }
  rewrite <- Et. rewrite !(proj1 subst_ev). symmetry. apply HL.
  exact (proj2 so_ok s sig _ xs Es Hx).
Qed.

Fixpoint rwl (sig : list sort) (Ls : list lem) (t : tm) : option tm :=
  match Ls with [] => None | L :: Ls => match rw1 sig L t with Some t' => Some t' | None => rwl sig Ls t end end.
Lemma rwl_ev : forall sig Ls t t' xs, Forall valid Ls -> sorted sig xs -> rwl sig Ls t = Some t' -> ev t' xs = ev t xs.
Proof.
  intros sig; induction Ls as [|L Ls IH]; intros t t' xs HV Hx H; [discriminate|]. inversion HV; subst. cbn in H.
  destruct (rw1 sig L t) eqn:E; [injection H as <-; apply (rw1_ev sig L); assumption|apply IH; assumption].
Qed.

(** ** Normalisation.  [osig] is the signature where it is known; inside the
    bodies of recursions it is not, and only the laws apply there. *)
Definition okS (osig : option (list sort)) (xs : list tr) : Prop :=
  match osig with Some sig => sorted sig xs | None => True end.
Definition sigOf (osig : option (list sort)) (gs : tms) : option (list sort) :=
  match osig with Some sig => sos sig gs | None => None end.
Lemma sigOf_ok : forall osig gs xs, okS osig xs -> okS (sigOf osig gs) (evs gs xs).
Proof.
  intros [sig|] gs xs H; cbn; [|exact I].
  destruct (sos sig gs) as [sg|] eqn:E; [exact (proj2 so_ok gs sig sg xs E H)|exact I].
Qed.

Definition top (Ls : list lem) (osig : option (list sort)) (t : tm) : option tm :=
  match law t with
  | Some t' => Some t'
  | None => match osig with Some sig => rwl sig Ls t | None => None end
  end.
Lemma top_ev : forall Ls osig t t' xs, Forall valid Ls -> okS osig xs -> top Ls osig t = Some t' -> ev t' xs = ev t xs.
Proof.
  intros Ls osig t t' xs HV Hx H. unfold top in H. destruct (law t) eqn:E.
  - injection H as <-. apply law_ev, E.
  - destruct osig as [sig|]; [|discriminate]. apply (rwl_ev sig Ls); assumption.
Qed.

Fixpoint nrm (Ls : list lem) (fuel : nat) (osig : option (list sort)) (t : tm) : tm :=
  match fuel with
  | 0 => t
  | S f =>
      let t1 := match t with
                | Cp h gs => Cp (nrm Ls f (sigOf osig gs) h)
                    ((fix ns (ts : tms) : tms := match ts with Tn => Tn | Tc u us => Tc (nrm Ls f osig u) (ns us) end) gs)
                | Rc g h => Rc (nrm Ls f None g) (nrm Ls f None h)
                | Lr g h => Lr (nrm Ls f None g) (nrm Ls f None h)
                | _ => t
                end in
      match top Ls osig t1 with Some t2 => nrm Ls f osig t2 | None => t1 end
  end.
Fixpoint nrms (Ls : list lem) (f : nat) (osig : option (list sort)) (ts : tms) : tms :=
  match ts with Tn => Tn | Tc t ts => Tc (nrm Ls f osig t) (nrms Ls f osig ts) end.
Definition pre (Ls : list lem) (f : nat) (osig : option (list sort)) (t : tm) : tm :=
  match t with
  | Cp h gs => Cp (nrm Ls f (sigOf osig gs) h) (nrms Ls f osig gs)
  | Rc g h => Rc (nrm Ls f None g) (nrm Ls f None h)
  | Lr g h => Lr (nrm Ls f None g) (nrm Ls f None h)
  | _ => t
  end.
Lemma nrm_S : forall Ls f osig t, nrm Ls (S f) osig t =
  match top Ls osig (pre Ls f osig t) with Some t2 => nrm Ls f osig t2 | None => pre Ls f osig t end.
Proof.
  intros Ls f osig t; destruct t; cbn [nrm pre]; try reflexivity.
  assert (E : forall ts, (fix ns (ts : tms) : tms := match ts with Tn => Tn | Tc u us => Tc (nrm Ls f osig u) (ns us) end) ts = nrms Ls f osig ts)
    by (induction ts; cbn; [reflexivity|]; rewrite IHts; reflexivity).
  rewrite E. reflexivity.
Qed.

Lemma nrm_ev : forall Ls, Forall valid Ls -> forall fuel osig t xs, okS osig xs -> ev (nrm Ls fuel osig t) xs = ev t xs.
Proof.
  intros Ls HV. induction fuel as [|f IH]; [reflexivity|].
  assert (IHs : forall osig ts xs, okS osig xs -> evs (nrms Ls f osig ts) xs = evs ts xs).
  { intros osig; induction ts; intros xs Hx; cbn; [reflexivity|]. rewrite (IH osig t xs Hx), (IHts xs Hx). reflexivity. }
  assert (E1 : forall osig t ys, okS osig ys -> ev (pre Ls f osig t) ys = ev t ys).
  { intros osig t ys Hy. destruct t; try reflexivity.
    - cbn [pre ev]. rewrite (IHs osig t0 ys Hy). apply IH, sigOf_ok, Hy.
    - cbn [pre ev]. generalize (hd Lv ys). induction t; cbn; try (apply IH; exact I).
      rewrite IH by exact I. rewrite IHt. reflexivity.
    - cbn [pre ev]. generalize (hd Lv ys). induction t; cbn; try (apply IH; exact I).
      rewrite IH by exact I. rewrite IHt2. reflexivity. }
  intros osig t xs Hx. rewrite nrm_S.
  destruct (top Ls osig (pre Ls f osig t)) eqn:E; [rewrite (IH osig t0 xs Hx), (top_ev Ls osig _ t0 xs HV Hx E)|]; apply E1, Hx.
Qed.

(** ** Parameters that do not read the first argument; passing arguments on *)
Fixpoint indep0 (t : tm) : bool :=
  match t with Zr | Nl => true | Pr i => negb (Nat.eqb i 0) | Cp _ gs => indep0s gs | _ => false end
with indep0s (ts : tms) : bool :=
  match ts with Tn => true | Tc t ts => indep0 t && indep0s ts end.
Lemma indep0_ev : (forall t, indep0 t = true -> forall x y rest, ev t (x :: rest) = ev t (y :: rest)) /\
                  (forall ts, indep0s ts = true -> forall x y rest, evs ts (x :: rest) = evs ts (y :: rest)).
Proof.
  apply (tm_mut (fun t => indep0 t = true -> forall x y rest, ev t (x :: rest) = ev t (y :: rest))
                (fun ts => indep0s ts = true -> forall x y rest, evs ts (x :: rest) = evs ts (y :: rest)));
  intros; cbn in *; try discriminate; try reflexivity.
  - destruct n; [discriminate|reflexivity].
  - rewrite (H0 H1 x y rest); reflexivity.
  - apply andb_true_iff in H1 as [? ?]; f_equal; eauto.
Qed.

Fixpoint prs (i k : nat) : tms := match k with 0 => Tn | S k => Tc (Pr i) (prs (S i) k) end.
Lemma prs_ev : forall rest pre, evs (prs (length pre) (length rest)) (pre ++ rest) = rest.
Proof.
  induction rest as [|r rest IH]; intros pre; [reflexivity|]. cbn [length prs evs ev].
  rewrite app_nth2 by lia. rewrite Nat.sub_diag. cbn [nth]. f_equal.
  replace (pre ++ r :: rest) with ((pre ++ [r]) ++ rest) by (rewrite <- app_assoc; reflexivity).
  replace (S (length pre)) with (length (pre ++ [r])) by (rewrite length_app; cbn; lia). apply IH.
Qed.
Lemma prs1_ev : forall y rest, evs (prs 1 (length rest)) (y :: rest) = rest.
Proof. intros y rest. exact (prs_ev rest [y]). Qed.
Lemma prs2_ev : forall y z rest, evs (prs 2 (length rest)) (y :: z :: rest) = rest.
Proof. intros y z rest. exact (prs_ev rest [y; z]). Qed.

(** Parameters at (y, ys, rest) read as at (ys, rest). *)
Fixpoint shift (k : nat) (ps : tms) : tms :=
  match ps with Tn => Tn | Tc p ps => Tc (Cp p (Tc (Pr 1) (prs 2 k))) (shift k ps) end.
Lemma shift_ev : forall ps y ys rest, evs (shift (length rest) ps) (y :: ys :: rest) = evs ps (ys :: rest).
Proof.
  induction ps as [|p ps IH]; intros; cbn [shift evs]; [reflexivity|]. rewrite IH. f_equal.
  cbn [ev evs]. rewrite prs2_ev. reflexivity.
Qed.

(** ** The guessed recursion: a step term at (x.., acc, rest) is read off the
    left side at a constructor, with the left side at the tail as the
    accumulator.  The guess needs no proof: each side is then proved equal to it. *)
Fixpoint absT (k : nat) (u t : tm) : option tm :=
  if tm_beq t u then Some (Pr k) else
  match t with
  | Zr => Some Zr | Nl => Some Nl
  | Sc => if Nat.leb 1 k then Some Sc else None
  | Cn => if Nat.leb 2 k then Some Cn else None
  | Pr i => Some (if Nat.ltb i k then Pr i else Pr (S i))
  | Cp h gs => match absTs k u gs with Some gs' => Some (Cp h gs') | None => None end
  | _ => None
  end
with absTs (k : nat) (u : tm) (ts : tms) : option tms :=
  match ts with
  | Tn => Some Tn
  | Tc t ts => match absT k u t, absTs k u ts with Some t', Some ts' => Some (Tc t' ts') | _, _ => None end
  end.

Section Prover.
Variable nf : option (list sort) -> tm -> tm.
Hypothesis nf_ev : forall osig t xs, okS osig xs -> ev (nf osig t) xs = ev t xs.

Definition guess (sig : list sort) (f : tm) : option tm :=
  match sig with
  | SN :: rest =>
      let k := length rest in
      let u := nf (Some sig) (Cp f (Tc (Pr 0) (prs 1 k))) in
      let st := nf (Some sig) (Cp f (Tc (Cp Sc (T1 (Pr 0))) (prs 1 k))) in
      match absT 1 u st with Some H => Some (Cp (Rc (Cp f (Tc Zr (prs 0 k))) H) (Tc (Pr 0) (prs 1 k))) | None => None end
  | SL :: rest =>
      let k := length rest in
      let sig' := SN :: SL :: rest in
      let u := nf (Some sig') (Cp f (Tc (Pr 1) (prs 2 k))) in
      let st := nf (Some sig') (Cp f (Tc (Cp Cn (T2 (Pr 0) (Pr 1))) (prs 2 k))) in
      match absT 2 u st with Some H => Some (Cp (Lr (Cp f (Tc Nl (prs 0 k))) H) (Tc (Pr 0) (prs 1 k))) | None => None end
  | [] => None
  end.

Fixpoint sen (fuel : nat) (sig : list sort) (f g : tm) : bool :=
  match fuel with
  | 0 => false
  | S fu =>
      let a := nf (Some sig) f in let b := nf (Some sig) g in
      let rr (f g : tm) :=
        match sig, g with
        | SN :: rest, Cp (Rc G H) (Tc (Pr 0) ps) =>
            if indep0s ps then
              if sen fu sig (Cp f (Tc Zr (prs 1 (length rest)))) (Cp G ps)
              then sen fu sig (Cp f (Tc (Cp Sc (T1 (Pr 0))) (prs 1 (length rest)))) (Cp H (Tc (Pr 0) (Tc f ps)))
              else false
            else false
        | SL :: rest, Cp (Lr G H) (Tc (Pr 0) ps) =>
            if indep0s ps then
              if sen fu sig (Cp f (Tc Nl (prs 1 (length rest)))) (Cp G ps)
              then sen fu (SN :: SL :: rest) (Cp f (Tc (Cp Cn (T2 (Pr 0) (Pr 1))) (prs 2 (length rest))))
                     (Cp H (Tc (Pr 0) (Tc (Pr 1) (Tc (Cp f (Tc (Pr 1) (prs 2 (length rest)))) (shift (length rest) ps)))))
              else false
            else false
        | _, _ => false
        end in
      let cong (f g : tm) :=
        match g with
        | Cp h (Tc x rest) =>
            if tm_beq x (Pr 0) then false else
            if sen fu sig x (Pr 0) then sen fu sig f (Cp h (Tc (Pr 0) rest)) else false
        | _ => false
        end in
      let gs (f g : tm) :=
        match guess sig f with
        | Some R => if sen fu sig f R then sen fu sig g R else false
        | None => false
        end in
      if tm_beq a b then true else
      if rr a b then true else
      if rr b a then true else
      if cong a b then true else
      if cong b a then true else
      if gs a b then true else gs b a
  end.

Lemma Un_sym : forall sig f g, Un sig f g -> Un sig g f. Proof. intros sig f g H xs L. symmetry. apply H, L. Qed.
Lemma Un_trans : forall sig f g h, Un sig f g -> Un sig g h -> Un sig f h.
Proof. intros sig f g h H1 H2 xs L. rewrite (H1 xs L). apply H2, L. Qed.
Lemma Un_norm : forall sig f g, Un sig (nf (Some sig) f) (nf (Some sig) g) -> Un sig f g.
Proof. intros sig f g H xs L. rewrite <- (nf_ev (Some sig) f xs L), <- (nf_ev (Some sig) g xs L). apply H, L. Qed.

Lemma sorted_len : forall sig xs, sorted sig xs -> length xs = length sig.
Proof. intros sig xs H; induction H; cbn; auto. Qed.

Lemma recN_sound : forall rest f G H ps, indep0s ps = true ->
  Un (SN :: rest) (Cp f (Tc Zr (prs 1 (length rest)))) (Cp G ps) ->
  Un (SN :: rest) (Cp f (Tc (Cp Sc (T1 (Pr 0))) (prs 1 (length rest)))) (Cp H (Tc (Pr 0) (Tc f ps))) ->
  Un (SN :: rest) f (Cp (Rc G H) (Tc (Pr 0) ps)).
Proof.
  intros rest f G H ps Hi Hb Hs xs L. inversion L as [|s0 v sig0 rs Hv Hr]; subst.
  pose proof (sorted_len _ _ Hr) as Lr. rewrite <- Lr in Hb, Hs.
  change (ev f (v :: rs) = rv G H (evs ps (v :: rs)) v).
  assert (Ec : forall y, evs ps (y :: rs) = evs ps (Lv :: rs)) by (intros y; apply (proj2 indep0_ev ps Hi)).
  rewrite (Ec v). destruct (isnum_num v Hv) as [n ->]. clear Hv L.
  induction n as [|m IH].
  - pose proof (Hb (Lv :: rs) ltac:(constructor; [reflexivity|exact Hr])) as B.
    cbn [ev evs] in B. rewrite prs1_ev in B. exact B.
  - pose proof (Hs (num m :: rs) ltac:(constructor; [apply num_isnum|exact Hr])) as St.
    cbn [ev evs nth hd T1] in St. rewrite prs1_ev in St. cbn [num rv]. rewrite St, IH, (Ec (num m)). reflexivity.
Qed.

Lemma recL_sound : forall rest f G H ps, indep0s ps = true ->
  Un (SL :: rest) (Cp f (Tc Nl (prs 1 (length rest)))) (Cp G ps) ->
  Un (SN :: SL :: rest) (Cp f (Tc (Cp Cn (T2 (Pr 0) (Pr 1))) (prs 2 (length rest))))
     (Cp H (Tc (Pr 0) (Tc (Pr 1) (Tc (Cp f (Tc (Pr 1) (prs 2 (length rest)))) (shift (length rest) ps))))) ->
  Un (SL :: rest) f (Cp (Lr G H) (Tc (Pr 0) ps)).
Proof.
  intros rest f G H ps Hi Hb Hs xs L. inversion L as [|s0 v sig0 rs Hv Hr]; subst.
  pose proof (sorted_len _ _ Hr) as Lr. rewrite <- Lr in Hb, Hs.
  change (ev f (v :: rs) = lv G H (evs ps (v :: rs)) v).
  assert (Ec : forall y, evs ps (y :: rs) = evs ps (Lv :: rs)) by (intros y; apply (proj2 indep0_ev ps Hi)).
  rewrite (Ec v). destruct (islst_lst v Hv) as [l ->]. clear Hv L.
  induction l as [|y l IH].
  - pose proof (Hb (Lv :: rs) ltac:(constructor; [reflexivity|exact Hr])) as B.
    cbn [ev evs] in B. rewrite prs1_ev in B. exact B.
  - pose proof (Hs (num y :: lst l :: rs) ltac:(constructor; [apply num_isnum|constructor; [apply lst_islst|exact Hr]])) as St.
    cbn [ev evs nth hd T2] in St. rewrite prs2_ev, shift_ev in St. cbn [lst lv]. rewrite St, IH, (Ec (lst l)). reflexivity.
Qed.

Lemma cong_sound : forall sig h x0 rest f, Un sig x0 (Pr 0) -> Un sig f (Cp h (Tc (Pr 0) rest)) -> Un sig f (Cp h (Tc x0 rest)).
Proof.
  intros sig h x0 rest f H1 H2 xs L. rewrite (H2 xs L).
  change (ev h (ev (Pr 0) xs :: evs rest xs) = ev h (ev x0 xs :: evs rest xs)). rewrite (H1 xs L). reflexivity.
Qed.

Ltac ifs H := repeat match type of H with
  | (if ?c then _ else _) = true => let E := fresh "E" in destruct c eqn:E; [|try discriminate H]
  end.

Theorem sen_sound : forall fuel sig f g, sen fuel sig f g = true -> Un sig f g.
Proof.
  induction fuel as [|fu IH]; intros sig f g H; [discriminate|].
  apply Un_norm. cbn [sen] in H. set (a := nf (Some sig) f) in *. set (b := nf (Some sig) g) in *. clearbody a b.
  destruct (tm_beq a b) eqn:E0; [apply (proj1 beq_eq) in E0; subst; intros xs L; reflexivity|].
  assert (R : forall f g, (match sig, g with
        | SN :: rest, Cp (Rc G H) (Tc (Pr 0) ps) =>
            if indep0s ps then
              if sen fu sig (Cp f (Tc Zr (prs 1 (length rest)))) (Cp G ps)
              then sen fu sig (Cp f (Tc (Cp Sc (T1 (Pr 0))) (prs 1 (length rest)))) (Cp H (Tc (Pr 0) (Tc f ps)))
              else false
            else false
        | SL :: rest, Cp (Lr G H) (Tc (Pr 0) ps) =>
            if indep0s ps then
              if sen fu sig (Cp f (Tc Nl (prs 1 (length rest)))) (Cp G ps)
              then sen fu (SN :: SL :: rest) (Cp f (Tc (Cp Cn (T2 (Pr 0) (Pr 1))) (prs 2 (length rest))))
                     (Cp H (Tc (Pr 0) (Tc (Pr 1) (Tc (Cp f (Tc (Pr 1) (prs 2 (length rest)))) (shift (length rest) ps)))))
              else false
            else false
        | _, _ => false end) = true -> Un sig f g).
  { intros f0 g0 Hr. destruct sig as [|[|] rest]; [discriminate| |].
    - destruct g0 as [| | |h gs| | | |]; try discriminate. destruct h as [| | | |G H0| | |]; try discriminate.
      destruct gs as [|p ps]; try discriminate. destruct p as [| |[|i]| | | | |]; try discriminate.
      ifs Hr. apply recN_sound; [assumption|apply IH; assumption|apply IH; assumption].
    - destruct g0 as [| | |h gs| | | |]; try discriminate. destruct h as [| | | | | | |G H0]; try discriminate.
      destruct gs as [|p ps]; try discriminate. destruct p as [| |[|i]| | | | |]; try discriminate.
      ifs Hr. apply recL_sound; [assumption|apply IH; assumption|apply IH; assumption]. }
  assert (C : forall f g, (match g with
        | Cp h (Tc x rest) =>
            if tm_beq x (Pr 0) then false else
            if sen fu sig x (Pr 0) then sen fu sig f (Cp h (Tc (Pr 0) rest)) else false
        | _ => false end) = true -> Un sig f g).
  { intros f0 g0 Hc. destruct g0 as [| | |h gs| | | |]; try discriminate. destruct gs as [|x0 rest]; try discriminate.
    destruct (tm_beq x0 (Pr 0)); [discriminate|]. ifs Hc. apply cong_sound; apply IH; assumption. }
  assert (G : forall f g, (match guess sig f with
        | Some R => if sen fu sig f R then sen fu sig g R else false
        | None => false end) = true -> Un sig f g).
  { intros f0 g0 Hg. destruct (guess sig f0) as [R0|]; [|discriminate]. ifs Hg.
    apply (Un_trans _ _ R0); [apply IH, E|apply Un_sym, IH, Hg]. }
  ifs H; first [apply (R a b); assumption | apply Un_sym, (R b a); assumption
               | apply (C a b); assumption | apply Un_sym, (C b a); assumption
               | apply (G a b); assumption | apply Un_sym, (G b a); assumption].
Qed.
End Prover.

(** The prover with lemmas. *)
Definition senL (Ls : list lem) : nat -> list sort -> tm -> tm -> bool := sen (nrm Ls 12).
Theorem senL_sound : forall Ls, Forall valid Ls -> forall fuel sig f g, senL Ls fuel sig f g = true -> Un sig f g.
Proof. intros Ls HV. exact (sen_sound (nrm Ls 12) (nrm_ev Ls HV 12)). Qed.

(** ** Examples *)
Definition add : tm := Rc (Pr 0) (Cp Sc (T1 (Pr 1))).
Definition apnd : tm := Lr (Pr 0) (Cp Cn (T2 (Pr 0) (Pr 2))).
Definition len : tm := Lr Zr (Cp Sc (T1 (Pr 2))).
Definition rev : tm := Lr Nl (Cp apnd (T2 (Pr 2) (Cp Cn (T2 (Pr 0) Nl)))).
Definition mapS : tm := Lr Nl (Cp Cn (T2 (Cp Sc (T1 (Pr 0))) (Pr 2))).
Definition sum : tm := Lr Zr (Cp add (T2 (Pr 0) (Pr 2))).
Definition ap1 h a := Cp h (T1 a). Definition ap2 h a b := Cp h (T2 a b).
Definition single (a : tm) : tm := Cp Cn (T2 a Nl).
Definition x := Pr 0. Definition y := Pr 1. Definition z := Pr 2.

(** What the programs compute. *)
Lemma num_inj : forall m n, num m = num n -> m = n.
Proof. induction m; intros [|n] H; cbn in H; try discriminate; [reflexivity|]. injection H as H. f_equal. auto. Qed.
Lemma lst_inj : forall a b, lst a = lst b -> a = b.
Proof. induction a; intros [|y' b] H; cbn in H; try discriminate; [reflexivity|]. injection H as H1 H2.
  apply num_inj in H1. subst. f_equal. auto. Qed.
Lemma add_spec : forall m n, ev add [num m; num n] = num (m + n).
Proof. intros m n. change (rv (Pr 0) (Cp Sc (T1 (Pr 1))) [num n] (num m) = num (m + n)).
  induction m as [|m IH]; [reflexivity|]. change (Sv (rv (Pr 0) (Cp Sc (T1 (Pr 1))) [num n] (num m)) = num (S m + n)).
  rewrite IH. reflexivity. Qed.
Lemma app_spec : forall a b, ev apnd [lst a; lst b] = lst (a ++ b).
Proof. intros a b. change (lv (Pr 0) (Cp Cn (T2 (Pr 0) (Pr 2))) [lst b] (lst a) = lst (a ++ b)).
  induction a as [|y0 a IH]; [reflexivity|].
  change (Fv (num y0) (lv (Pr 0) (Cp Cn (T2 (Pr 0) (Pr 2))) [lst b] (lst a)) = lst ((y0 :: a) ++ b)).
  rewrite IH. reflexivity. Qed.
Lemma len_spec : forall a, ev len [lst a] = num (length a).
Proof. intros a. change (lv Zr (Cp Sc (T1 (Pr 2))) [] (lst a) = num (length a)).
  induction a as [|y0 a IH]; [reflexivity|]. change (Sv (lv Zr (Cp Sc (T1 (Pr 2))) [] (lst a)) = num (length (y0 :: a))).
  rewrite IH. reflexivity. Qed.
Lemma rev_spec : forall a, ev rev [lst a] = lst (List.rev a).
Proof. intros a. change (lv Nl (Cp apnd (T2 (Pr 2) (Cp Cn (T2 (Pr 0) Nl)))) [] (lst a) = lst (List.rev a)).
  induction a as [|y0 a IH]; [reflexivity|].
  change (ev apnd [lv Nl (Cp apnd (T2 (Pr 2) (Cp Cn (T2 (Pr 0) Nl)))) [] (lst a); lst [y0]] = lst (List.rev (y0 :: a))).
  rewrite IH, app_spec. reflexivity. Qed.
Lemma mapS_spec : forall a, ev mapS [lst a] = lst (map S a).
Proof. intros a. change (lv Nl (Cp Cn (T2 (Cp Sc (T1 (Pr 0))) (Pr 2))) [] (lst a) = lst (map S a)).
  induction a as [|y0 a IH]; [reflexivity|].
  change (Fv (num (S y0)) (lv Nl (Cp Cn (T2 (Cp Sc (T1 (Pr 0))) (Pr 2))) [] (lst a)) = lst (map S (y0 :: a))).
  rewrite IH. reflexivity. Qed.
Lemma sum_spec : forall a, ev sum [lst a] = num (list_sum a).
Proof. intros a. change (lv Zr (Cp add (T2 (Pr 0) (Pr 2))) [] (lst a) = num (list_sum a)).
  induction a as [|y0 a IH]; [reflexivity|].
  change (ev add [num y0; lv Zr (Cp add (T2 (Pr 0) (Pr 2))) [] (lst a)] = num (list_sum (y0 :: a))).
  rewrite IH, add_spec. reflexivity. Qed.

Ltac srtd := repeat (apply Forall2_cons; [first [apply lst_islst|apply num_isnum]|]); apply Forall2_nil.

(** The lemmas, each proved by the prover with the lemmas before it. *)
Definition L_an := mkL [SL] (ap2 apnd x Nl) x.
Definition L_aa := mkL [SL; SL; SL] (ap2 apnd (ap2 apnd x y) z) (ap2 apnd x (ap2 apnd y z)).
Definition L_rs := mkL [SL; SN] (ap1 rev (ap2 apnd x (single y))) (Cp Cn (T2 y (ap1 rev x))).
Lemma check_an : senL [] 6 (lsig L_an) (lhs L_an) (rhs L_an) = true. Proof. vm_compute. reflexivity. Qed.
Lemma check_aa : senL [] 6 (lsig L_aa) (lhs L_aa) (rhs L_aa) = true. Proof. vm_compute. reflexivity. Qed.
Lemma check_rs : senL [L_an; L_aa] 6 (lsig L_rs) (lhs L_rs) (rhs L_rs) = true. Proof. vm_compute. reflexivity. Qed.
Lemma V2 : Forall valid [L_an; L_aa].
Proof. constructor; [exact (senL_sound [] (Forall_nil _) _ _ _ _ check_an)|constructor; [exact (senL_sound [] (Forall_nil _) _ _ _ _ check_aa)|constructor]]. Qed.
Lemma V3 : Forall valid [L_an; L_aa; L_rs].
Proof. pose proof (senL_sound _ V2 _ _ _ _ check_rs) as H. pose proof V2 as W. inversion W as [|? ? Va W1]; inversion W1 as [|? ? Vb _]. repeat constructor; assumption. Qed.

(** The verdicts. *)
Lemma check_len_app : senL [] 6 [SL; SL] (ap1 len (ap2 apnd x y)) (ap2 add (ap1 len x) (ap1 len y)) = true. Proof. vm_compute. reflexivity. Qed.
Lemma check_len_map : senL [] 6 [SL] (ap1 len (ap1 mapS x)) (ap1 len x) = true. Proof. vm_compute. reflexivity. Qed.
Lemma check_rev_app : senL [L_an; L_aa] 6 [SL; SL] (ap1 rev (ap2 apnd x y)) (ap2 apnd (ap1 rev y) (ap1 rev x)) = true. Proof. vm_compute. reflexivity. Qed.
Lemma check_rev_rev : senL [L_an; L_aa; L_rs] 6 [SL] (ap1 rev (ap1 rev x)) x = true. Proof. vm_compute. reflexivity. Qed.
Lemma check_sum_app : senL [] 6 [SL; SL] (ap1 sum (ap2 apnd x y)) (ap2 add (ap1 sum x) (ap1 sum y)) = true. Proof. vm_compute. reflexivity. Qed.
(** Refused: commutativity of append; length of append is not the length of the first;
    reverse is not the identity; reverse twice without the lemma for a singleton. *)
Lemma refuse_app_comm : senL [L_an; L_aa] 6 [SL; SL] (ap2 apnd x y) (ap2 apnd y x) = false. Proof. vm_compute. reflexivity. Qed.
Lemma refuse_len_app : senL [] 6 [SL; SL] (ap1 len (ap2 apnd x y)) (ap1 len x) = false. Proof. vm_compute. reflexivity. Qed.
Lemma refuse_rev : senL [L_an; L_aa; L_rs] 6 [SL] (ap1 rev x) x = false. Proof. vm_compute. reflexivity. Qed.
Lemma refuse_rev_rev : senL [L_an; L_aa] 6 [SL] (ap1 rev (ap1 rev x)) x = false. Proof. vm_compute. reflexivity. Qed.

(** ** The theorems, read on lists of numbers *)
Theorem app_nil_by_prover : forall (a : list nat), a ++ [] = a.
Proof.
  intros a. pose proof (senL_sound [] (Forall_nil _) _ _ _ _ check_an [lst a] ltac:(srtd)) as H.
  change (ev apnd [lst a; lst []] = lst a) in H. rewrite app_spec in H. exact (lst_inj _ _ H).
Qed.
Theorem app_assoc_by_prover : forall (a b c : list nat), (a ++ b) ++ c = a ++ (b ++ c).
Proof.
  intros a b c. pose proof (senL_sound [] (Forall_nil _) _ _ _ _ check_aa [lst a; lst b; lst c] ltac:(srtd)) as H.
  change (ev apnd [ev apnd [lst a; lst b]; lst c] = ev apnd [lst a; ev apnd [lst b; lst c]]) in H.
  rewrite !app_spec in H. exact (lst_inj _ _ H).
Qed.
Theorem len_app_by_prover : forall (a b : list nat), length (a ++ b) = length a + length b.
Proof.
  intros a b. pose proof (senL_sound [] (Forall_nil _) _ _ _ _ check_len_app [lst a; lst b] ltac:(srtd)) as H.
  change (ev len [ev apnd [lst a; lst b]] = ev add [ev len [lst a]; ev len [lst b]]) in H.
  rewrite app_spec, !len_spec, add_spec in H. exact (num_inj _ _ H).
Qed.
Theorem len_map_by_prover : forall (a : list nat), length (map S a) = length a.
Proof.
  intros a. pose proof (senL_sound [] (Forall_nil _) _ _ _ _ check_len_map [lst a] ltac:(srtd)) as H.
  change (ev len [ev mapS [lst a]] = ev len [lst a]) in H. rewrite mapS_spec, !len_spec in H. exact (num_inj _ _ H).
Qed.
Theorem rev_app_by_prover : forall (a b : list nat), List.rev (a ++ b) = List.rev b ++ List.rev a.
Proof.
  intros a b. pose proof (senL_sound _ V2 _ _ _ _ check_rev_app [lst a; lst b] ltac:(srtd)) as H.
  change (ev rev [ev apnd [lst a; lst b]] = ev apnd [ev rev [lst b]; ev rev [lst a]]) in H.
  rewrite !app_spec, !rev_spec, app_spec in H. exact (lst_inj _ _ H).
Qed.
Theorem rev_rev_by_prover : forall (a : list nat), List.rev (List.rev a) = a.
Proof.
  intros a. pose proof (senL_sound _ V3 _ _ _ _ check_rev_rev [lst a] ltac:(srtd)) as H.
  change (ev rev [ev rev [lst a]] = lst a) in H. rewrite !rev_spec in H. exact (lst_inj _ _ H).
Qed.
Theorem sum_app_by_prover : forall (a b : list nat), list_sum (a ++ b) = list_sum a + list_sum b.
Proof.
  intros a b. pose proof (senL_sound [] (Forall_nil _) _ _ _ _ check_sum_app [lst a; lst b] ltac:(srtd)) as H.
  change (ev sum [ev apnd [lst a; lst b]] = ev add [ev sum [lst a]; ev sum [lst b]]) in H.
  rewrite app_spec, !sum_spec, add_spec in H. exact (num_inj _ _ H).
Qed.

Print Assumptions rev_rev_by_prover.
Print Assumptions sum_app_by_prover.
