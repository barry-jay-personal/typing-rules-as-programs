(** * r53 (2026-12-03): propositions in the tree kernel -- a case split.
    A proposition is a term; it holds at arity N when it equals zero there.
    Tag 9, cases:  Fk (Fk C0 C1) (Fk A B)  with  A = Rc(G,H) (c, ps):
      C0 proves  G (ps[c:=0]) = B[c:=0]                    (c = 0, used as a rewrite)
      C1 proves  H (pred c, Rc(G,H) (pred c, ps), ps) = B   (c a successor)
    at the same numeral arity N; then A = B at N.  Implication
    imp p q = Rc(P0, 0) (p, q) is a recursion on p, so a case split on p
    proves it.  Example: a <= b  ==>  a <= b + c (r33's le_add). *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree.
From Reflect Require Import r28 r42 r45 r48 r51.

(** Replace the term c by zero, at the top level of a term. *)
Fixpoint replT (c t : Combination) {struct t} : Combination :=
  if ceqT t c then Lf else
  match t with
  | Fk (Fk H T) Lf => Fk (Fk H (replTs c T)) Lf
  | _ => t
  end
with replTs (c T : Combination) {struct T} : Combination :=
  match T with Fk a T2 => Fk (replT c a) (replTs c T2) | _ => T end.

Lemma replT_ev_n : forall n t, csz t <= n -> forall c xs, evT c xs = Lv ->
  evT (replT c t) xs = evT t xs /\ evTs (replTs c t) xs = evTs t xs.
Proof.
  induction n as [|n IH]; intros t Hs c xs Hc; [destruct t; cbn in Hs; lia|].
  split.
  - destruct t as [|u|a b]; cbn [replT]; destruct (ceqT _ c) eqn:E;
      try (apply ceqT_true in E; subst; rewrite Hc; reflexivity); try reflexivity.
    destruct a as [|a1|H T]; try reflexivity. destruct b as [|w|b1 b2]; try reflexivity.
    cbn [csz] in Hs. cbv beta iota. rewrite !evT_cp.
    rewrite (proj2 (IH T ltac:(lia) c xs Hc)). reflexivity.
  - destruct t as [|u|a b]; cbn [replTs evTs]; try reflexivity. cbn [csz] in Hs.
    rewrite (proj1 (IH a ltac:(lia) c xs Hc)), (proj2 (IH b ltac:(lia) c xs Hc)). reflexivity.
Qed.

(** pred, as a recursion, and pred c *)
Definition predT : Combination := rcT Lf P0.
Definition pcT (c : Combination) : Combination := cpT predT (Fk c Lf).

Fixpoint chk4 (C : Combination) : option Combination :=
  match C with
  | Fk tag P =>
    match tag with
    | Lf => match P with Fk A N => Some (Fk (Fk A A) N) | _ => None end
    | Sm t1 =>
      match t1 with
      | Lf => match chk4 P with Some (Fk (Fk A B) N) => Some (Fk (Fk B A) N) | _ => None end
      | Sm t2 =>
        match t2 with
        | Lf => match P with Fk A N => match lawT A with Some B => Some (Fk (Fk A B) N) | None => None end | _ => None end
        | Sm t3 =>
          match t3 with
          | Lf =>
            match P with
            | Fk C1 C2 =>
              match chk4 C1 with
              | Some (Fk (Fk A B) N) =>
                match chk4 C2 with
                | Some (Fk (Fk B2 D) N2) => if ceqT (Fk B N) (Fk B2 N2) then Some (Fk (Fk A D) N) else None
                | _ => None end
              | _ => None end
            | _ => None end
          | Sm t4 =>
            match t4 with
            | Lf =>
              match P with
              | Fk H CN => match CN with
                           | Fk Cs N => match chks4 Cs N with Some (Fk T T2) => Some (Fk (Fk (cpT H T) (cpT H T2)) N) | _ => None end
                           | _ => None end
              | _ => None end
            | Sm t5 =>
              match t5 with
              | Lf =>
                match P with
                | Fk C1 T => match chk4 C1 with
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
                            match chk4 Cb with
                            | Some Sb =>
                              match Sb with
                              | Fk _ (Sm K) =>
                                match chk4 Cs with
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
                    | Fk C1 N2 => match chk4 C1 with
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
                          match chk4 C1 with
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
                                          match chk4 C0 with
                                          | Some (Fk S0 N) =>
                                            match N with
                                            | Fk _ _ => None
                                            | _ =>
                                              match chk4 C1 with
                                              | Some S1 =>
                                                if ceqT S0 (Fk (cpT G (replTs c ps)) (replT c B))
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
                    | _ => None end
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
with chks4 (Cs N : Combination) : option Combination :=
  match Cs with
  | Lf => Some (Fk Lf Lf)
  | Fk C1 Cs1 =>
    match chk4 C1 with
    | Some (Fk (Fk A B) N1) =>
      match chks4 Cs1 N with
      | Some (Fk T T2) => if ceqT N1 N then Some (Fk (Fk A T) (Fk B T2)) else None
      | _ => None end
    | _ => None end
  | _ => None
  end.



Lemma hN_cases : forall N G H w c ps B,
  match N with Fk _ _ => False | _ => True end ->
  holdsN N (cpT G (replTs c ps)) (replT c B) ->
  holdsN N (cpT H (Fk (pcT c) (Fk (cpT (Fk (Fk G H) (Sm w)) (Fk (pcT c) ps)) ps))) B ->
  holdsN N (cpT (Fk (Fk G H) (Sm w)) (Fk c ps)) B.
Proof.
  intros N G H w c ps B HN U0 U1.
  assert (G0 : UTn (natOf N) (cpT G (replTs c ps)) (replT c B)) by (destruct N; [exact U0|exact U0|contradiction]).
  assert (G1 : UTn (natOf N) (cpT H (Fk (pcT c) (Fk (cpT (Fk (Fk G H) (Sm w)) (Fk (pcT c) ps)) ps))) B)
    by (destruct N; [exact U1|exact U1|contradiction]).
  assert (Gl : UTn (natOf N) (cpT (Fk (Fk G H) (Sm w)) (Fk c ps)) B).
  { intros xs L Nx. pose proof (proj1 (evT_num_n (csz c) c (le_n _) xs Nx)) as Nc.
    destruct (isnum_num _ Nc) as [[|m] Ec].
    - pose proof (G0 xs L Nx) as E0. unfold cpT in *. rewrite evT_cp in *.
      rewrite (proj2 (replT_ev_n (csz ps) ps (le_n _) c xs Ec)) in E0.
      rewrite (proj1 (replT_ev_n (csz B) B (le_n _) c xs Ec)) in E0.
      cbn [evTs]. rewrite Ec. cbn [num]. rewrite evT_rc. exact E0.
    - pose proof (G1 xs L Nx) as E1.
      assert (Ep : evT (pcT c) xs = num m)
        by (unfold pcT, cpT, predT, rcT; rewrite evT_cp; cbn [evTs]; rewrite Ec; reflexivity).
      unfold cpT in E1. rewrite evT_cp in E1. cbn [evTs] in E1. rewrite evT_cp in E1. cbn [evTs] in E1.
      rewrite Ep in E1. rewrite evT_rc in E1.
      unfold cpT. rewrite evT_cp. cbn [evTs]. rewrite Ec. rewrite evT_rc. cbn [rvT]. exact E1. }
  destruct N; [exact Gl|exact Gl|contradiction].
Qed.

Lemma chk4_sound_n : forall n C, csz C <= n ->
  (forall S, chk4 C = Some S -> exists A B N, S = Fk (Fk A B) N /\ holdsN N A B) /\
  (forall N S, chks4 C N = Some S -> exists T T2, S = Fk T T2 /\ holdsTs N T T2).
Proof.
  induction n as [|n IH]; intros C Hs; [destruct C; cbn in Hs; lia|].
  split; [intros S E|intros N0 S E]; destruct C as [|C0|C1 C2]; cbn [chk4 chks4] in E; try discriminate;
  repeat match type of E with
  | context [match ?x with _ => _ end] => let V := fresh "V" in destruct x eqn:V; try discriminate E
  | context [if ?x then _ else _] => let V := fresh "V" in destruct x eqn:V; try discriminate E
  end;
  injection E as <-;
  repeat match goal with
  | V : _ && _ = true |- _ => apply andb_true_iff in V as [? ?]
  | V : ceqT ?a ?b = true |- _ => apply ceqT_true in V; unfold baseS, stepS in V; first [injection V as; subst | subst]
  | V : chk4 ?D = Some _ |- _ =>
      let K := fresh "K" in let U := fresh "U" in
      destruct (proj1 (IH D ltac:(cbn [csz] in Hs; lia)) _ V) as [? [? [? [K U]]]]; injection K as; subst; clear V
  | V : chks4 ?D ?M = Some _ |- _ =>
      let K := fresh "K" in let U := fresh "U" in
      destruct (proj2 (IH D ltac:(cbn [csz] in Hs; lia)) _ _ V) as [? [? [K U]]]; injection K as; subst; clear V
  end.
  all: try (do 3 eexists; split; [reflexivity|]); try (do 2 eexists; split; [reflexivity|]).
  all: first [ apply hN_refl | apply hN_sym; assumption | apply hN_law; assumption
             | eapply hN_trans; eassumption | apply hN_congT; assumption | apply hN_congH; assumption
             | eapply hN_weaken; eassumption | apply hN_ind; assumption
             | eapply hN_inst; [eassumption|exact I|exact I|eassumption]
             | eapply hN_cases; [exact I|eassumption|eassumption]
             | apply hTs_nil | apply hTs_cons; assumption ].
Qed.

Theorem chk4_sound : forall C A B N, chk4 C = Some (Fk (Fk A B) N) -> holdsN N A B.
Proof.
  intros C A B N E. destruct (proj1 (chk4_sound_n (csz C) C (le_n _)) _ E) as [A' [B' [N' [K U]]]].
  injection K as -> -> ->. exact U.
Qed.
Print Assumptions chk4_sound.

(** ** Connectives *)
Definition monR : Combination := rcT P0 (pcT Pr1).          (** mon (a, b) = b - a *)
Definition mon (a b : Combination) : Combination := cpT monR (Fk a (Fk b Lf)).
Definition leT (a b : Combination) : Combination := mon b a.  (** a <= b  is  a - b = 0 *)
Definition impR : Combination := rcT P0 Lf.                   (** if p = 0 then q else 0 *)
Definition impT (p q : Combination) : Combination := cpT impR (Fk p (Fk q Lf)).
Definition cCases (C0 C1 A B : Combination) := Fk (tg 9) (Fk (Fk C0 C1) (Fk A B)).

(** ** a <= b  ==>  a <= b + c *)
Definition L_ma_s := search 5 (mon (add P0 Pr1) Pr2) (mon Pr1 (mon P0 Pr2)) N3.     (** z - (x+y) = (z-x) - y *)
Lemma L_ma_ok : chk4 L_ma_s = Some (Fk (Fk (mon (add P0 Pr1) Pr2) (mon Pr1 (mon P0 Pr2))) N3).
Proof. vm_compute. reflexivity. Qed.

Definition c0 : Combination := leT P0 Pr1.                     (** a <= b *)
Definition qa : Combination := leT P0 (add Pr1 Pr2).            (** a <= b + c,  i.e. a - (b+c) *)
Definition qb : Combination := mon Pr2 c0.                      (** (a - b) - c *)
(** qa = qb, an instance of z - (x+y) = (z-x) - y *)
Definition c_q : Combination := viaC qa qb N3 (cInst L_ma_s (Fk Pr1 (Fk Pr2 (Fk P0 Lf))) N3).
Definition c_cong : Combination := cCongT impR (Fk (cRefl c0 N3) (Fk c_q Lf)) N3.
(** the case split on a - b: if it is 0, then (a - b) - c becomes 0 - c *)
Definition psq : Combination := Fk qb Lf.
Definition A0 : Combination := cpT P0 (replTs c0 psq).
Definition A1 : Combination := cpT Lf (Fk (pcT c0) (Fk (cpT impR (Fk (pcT c0) psq)) psq)).
Definition c_split : Combination := cCases (search 4 A0 Lf N3) (joinC A1 Lf N3) (impT c0 qb) Lf.
Definition c_leadd : Combination := cTrans c_cong c_split.
Lemma c_leadd_ok : chk4 c_leadd = Some (Fk (Fk (impT c0 qa) Lf) N3). Proof. vm_compute. reflexivity. Qed.

(** Read on numbers: a <= b implies a <= b + c. *)
Theorem le_add_by_tree_certificate : holdsN N3 (impT (leT P0 Pr1) (leT P0 (add Pr1 Pr2))) Lf.
Proof. exact (chk4_sound _ _ _ _ c_leadd_ok). Qed.
Print Assumptions le_add_by_tree_certificate.
