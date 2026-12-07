(** * r42 (2026-12-03): a tiny equational logic on trees, for the tree kernel.
    Terms are trees, read by [evT] at every tree:
      Lf                      zero
      Sm Lf                   successor
      Sm (Sm n)               projection n (n counted in stems)
      Fk (Fk H T) Lf          composition: H applied to the tuple T
      Fk (Fk G H) (Sm _)      recursion on the first argument, base G, step H
    a tuple being a right spine of forks ending in a leaf.  Every tree is a
    term, so no well-formedness check is needed.  A statement is a pair
    Fk A B, true when A and B agree at every argument list.  Certificates:
      Fk Lf A                 A = A
      Fk (Sm Lf) C            symmetry
      Fk (Sm (Sm Lf)) A       one law step at the top of A
      Fk (Fk C1 C2) Lf        transitivity
      Fk (Fk H Cs) (Sm Lf)    H T = H T', from the certificates Cs for T = T'
      Fk (Fk C T) (Sm (Sm _)) H T = H' T, from C for H = H' *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree.
From Reflect Require Import r28.

Fixpoint natOf (n : Combination) : nat := match n with Sm m => S (natOf m) | _ => 0 end.

Fixpoint evT (A : Combination) (xs : list tr) {struct A} : tr :=
  match A with
  | Lf => Lv
  | Sm Lf => Sv (hd Lv xs)
  | Sm (Sm n) => nth (natOf n) xs Lv
  | Fk (Fk H T) Lf =>
      evT H ((fix evTs (T : Combination) : list tr := match T with Fk t T => evT t xs :: evTs T | _ => [] end) T)
  | Fk (Fk G H) (Sm _) =>
      (fix r (v : tr) : tr := match v with Sv u => evT H (u :: r u :: tl xs) | _ => evT G (tl xs) end) (hd Lv xs)
  | _ => Lv
  end.
Fixpoint evTs (T : Combination) (xs : list tr) : list tr := match T with Fk t T => evT t xs :: evTs T xs | _ => [] end.
Lemma evT_cp : forall H T xs, evT (Fk (Fk H T) Lf) xs = evT H (evTs T xs).
Proof. intros H T xs. cbn [evT]. f_equal. induction T; cbn; auto. f_equal. exact IHT2. Qed.
Definition rvT (G H : Combination) (ps : list tr) : tr -> tr :=
  fix r (v : tr) : tr := match v with Sv u => evT H (u :: r u :: ps) | _ => evT G ps end.
Lemma evT_rc : forall G H w v ps, evT (Fk (Fk G H) (Sm w)) (v :: ps) = rvT G H ps v.
Proof. reflexivity. Qed.

Definition UT (A B : Combination) : Prop := forall xs, evT A xs = evT B xs.

(** ** One law step at the top *)
Fixpoint nthT (n T : Combination) : Combination :=
  match n, T with
  | Sm m, Fk _ T => nthT m T
  | _, Fk t _ => t
  | _, _ => Lf
  end.
Lemma nthT_ev : forall n T xs, evT (nthT n T) xs = nth (natOf n) (evTs T xs) Lv.
Proof. induction n; intros [| |t T] xs; cbn; auto. Qed.

Fixpoint mapcpT (T0 T : Combination) : Combination :=
  match T0 with Fk g T0 => Fk (Fk (Fk g T) Lf) (mapcpT T0 T) | _ => Lf end.
Lemma mapcpT_ev : forall T0 T xs, evTs (mapcpT T0 T) xs = evTs T0 (evTs T xs).
Proof. induction T0; intros T xs; cbn [mapcpT evTs]; auto. rewrite evT_cp, IHT0_2. reflexivity. Qed.

Definition lawT (A : Combination) : option Combination :=
  match A with
  | Fk A1 A2 =>
    match A2 with
    | Lf =>
      match A1 with
      | Fk H T =>
        match H with
        | Lf => Some Lf
        | Sm h1 => match h1 with Sm n => Some (nthT n T) | _ => None end
        | Fk H1 H2 =>
          match H2 with
          | Lf => match H1 with Fk H0 T0 => Some (Fk (Fk H0 (mapcpT T0 T)) Lf) | _ => None end
          | Sm w =>
            match H1 with
            | Fk G Hs =>
              match T with
              | Fk t R =>
                match t with
                | Lf => Some (Fk (Fk G R) Lf)
                | Fk t1 t2 =>
                  match t2 with
                  | Lf =>
                    match t1 with
                    | Fk s u2 =>
                      match s with
                      | Sm s1 =>
                        match s1 with
                        | Lf =>
                          match u2 with
                          | Fk a zz =>
                            match zz with
                            | Lf => Some (Fk (Fk Hs (Fk a (Fk (Fk (Fk H (Fk a R)) Lf) R))) Lf)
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
        end
      | _ => None end
    | _ => None end
  | _ => None
  end.

Lemma lawT_ev : forall A B, lawT A = Some B -> UT B A.
Proof.
  intros A B E xs. unfold lawT in E.
  repeat match type of E with
  | context [match ?x with Lf => _ | Sm _ => _ | Fk _ _ => _ end] => destruct x; try discriminate E
  end.
  all: injection E as <-.
  all: first [ rewrite !evT_cp, mapcpT_ev; reflexivity
             | rewrite evT_cp, nthT_ev; reflexivity
             | rewrite !evT_cp; reflexivity
             | repeat (first [rewrite evT_cp | progress cbn [evTs hd]]); rewrite !evT_rc; reflexivity ].
Qed.

(** ** The checker on certificate trees *)
Definition ceqT (a b : Combination) : bool := if combination_eq_dec a b then true else false.

Fixpoint chkT (C : Combination) : option Combination :=
  match C with
  | Fk Lf A => Some (Fk A A)
  | Fk (Sm Lf) C1 => match chkT C1 with Some (Fk A B) => Some (Fk B A) | _ => None end
  | Fk (Sm (Sm Lf)) A => match lawT A with Some B => Some (Fk A B) | None => None end
  | Fk (Fk C1 C2) Lf =>
      match chkT C1, chkT C2 with
      | Some (Fk A B), Some (Fk B' D) => if ceqT B B' then Some (Fk A D) else None
      | _, _ => None
      end
  | Fk (Fk H Cs) (Sm Lf) =>
      match chkTs Cs with Some (Fk T T') => Some (Fk (Fk (Fk H T) Lf) (Fk (Fk H T') Lf)) | _ => None end
  | Fk (Fk C1 T) (Sm (Sm _)) =>
      match chkT C1 with Some (Fk H H') => Some (Fk (Fk (Fk H T) Lf) (Fk (Fk H' T) Lf)) | _ => None end
  | _ => None
  end
with chkTs (Cs : Combination) : option Combination :=
  match Cs with
  | Lf => Some (Fk Lf Lf)
  | Fk C1 Cs1 =>
      match chkT C1, chkTs Cs1 with
      | Some (Fk A B), Some (Fk T T') => Some (Fk (Fk A T) (Fk B T'))
      | _, _ => None
      end
  | _ => None
  end.

Definition UTs (T T' : Combination) : Prop := forall xs, evTs T xs = evTs T' xs.

Lemma ceqT_true : forall a b, ceqT a b = true -> a = b.
Proof. intros a b E. unfold ceqT in E. destruct (combination_eq_dec a b); [assumption|discriminate]. Qed.
Lemma UT_sym : forall A B, UT A B -> UT B A. Proof. intros A B H xs. symmetry. apply H. Qed.
Lemma UT_trans : forall A B D, UT A B -> UT B D -> UT A D. Proof. intros A B D H1 H2 xs. rewrite H1. apply H2. Qed.
Lemma UT_congT : forall H T T', UTs T T' -> UT (Fk (Fk H T) Lf) (Fk (Fk H T') Lf).
Proof. intros H T T' U xs. rewrite !evT_cp, U. reflexivity. Qed.
Lemma UT_congH : forall H H' T, UT H H' -> UT (Fk (Fk H T) Lf) (Fk (Fk H' T) Lf).
Proof. intros H H' T U xs. rewrite !evT_cp. apply U. Qed.
Lemma UTs_cons : forall A B T T', UT A B -> UTs T T' -> UTs (Fk A T) (Fk B T').
Proof. intros A B T T' U Us xs. cbn [evTs]. rewrite U, Us. reflexivity. Qed.

Fixpoint csz (C : Combination) : nat := match C with Lf => 1 | Sm a => S (csz a) | Fk a b => S (csz a + csz b) end.

Lemma chkT_sound_n : forall n C, csz C <= n ->
  (forall S, chkT C = Some S -> exists A B, S = Fk A B /\ UT A B) /\
  (forall S, chkTs C = Some S -> exists T T', S = Fk T T' /\ UTs T T').
Proof.
  induction n as [|n IH]; intros C Hs; [destruct C; cbn in Hs; lia|].
  split; intros S E; destruct C as [|C0|C1 C2]; cbn [chkT chkTs] in E; try discriminate;
  repeat match type of E with
  | context [match ?x with _ => _ end] => let V := fresh "V" in destruct x eqn:V; try discriminate E
  | context [if ?x then _ else _] => let V := fresh "V" in destruct x eqn:V; try discriminate E
  end;
  injection E as <-;
  repeat match goal with
  | V : chkT ?D = Some (Fk _ _) |- _ =>
      let K := fresh "K" in let U := fresh "U" in
      destruct (proj1 (IH D ltac:(cbn [csz] in Hs; lia)) _ V) as [? [? [K U]]]; injection K as <- <-; clear V
  | V : chkTs ?D = Some (Fk _ _) |- _ =>
      let K := fresh "K" in let U := fresh "U" in
      destruct (proj2 (IH D ltac:(cbn [csz] in Hs; lia)) _ V) as [? [? [K U]]]; injection K as <- <-; clear V
  | V : ceqT _ _ = true |- _ => apply ceqT_true in V; subst
  end;
  do 2 eexists; (split; [reflexivity|]).
  all: first [ intros xs; reflexivity
             | apply UT_sym; assumption
             | apply UT_sym; intros xs; apply lawT_ev; assumption
             | eapply UT_trans; eassumption
             | apply UT_congT; assumption
             | apply UT_congH; assumption
             | apply UTs_cons; assumption ].
Qed.

Theorem chkT_sound : forall C S, chkT C = Some S -> exists A B, S = Fk A B /\ UT A B.
Proof. intros C. exact (proj1 (chkT_sound_n (csz C) C (le_n _))). Qed.
