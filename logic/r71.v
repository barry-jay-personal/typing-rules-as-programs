(** * r71 (2026-12-04): the instance rule as a typed program over proof types.
    inst_prf takes a pair p '* (qT T '* qT M): a proof p of A = B at N, a
    tuple of terms T and a signature M, both quoted.  Its eliminator reads
    A = B at N from the name of p's type, and T and M by unquoting the types
    of the second component; when N and M are not forks and instOK T N M
    (the conditions of rule 8 of chkL) it returns
      Proof[cpT A T = cpT B T at M],
    and otherwise it refuses.  Its carrier builds the quoted instance
    certificate Fk (tg 8) (Fk C1 (Fk T M)) from p's certificate and the two
    quoted values, under the name of the new statement.

    Value dependence.  The result type depends on the VALUES T and M, not
    only on the type of the argument, and yet there is no dependent function
    type.  The reason is that a quoted tree is concrete, and a concrete tree
    is its own type and its only value (concrete_is_self_typed,
    concrete_type_forces).  So the argument type Proof[S] '* (qT T '* qT M)
    already contains the values T and M, and an eliminator, which sees only
    the argument type, can compute a type from them.  The second component
    is a value promoted to a type by quotation; nothing else is needed. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r63 r64 r65 r66.
Open Scope string_scope.

Local Notation L := BigStep.functions.left_of.
Local Notation R := BigStep.functions.right_of.

Local Opaque qP dqP get_l get_r get_s equal chkLP get_par swn_prog trn_prog instOKP.

(** A quoted value is its own type: its only value is itself. *)
Lemma quoted_values_forced : forall O v T, infer O @ v ==> Sm (qT T) -> v = qT T.
Proof. intros O v T H. exact (concrete_type_forces O _ _ (qT_concrete T) H). Qed.

Definition nofk (c : Combination) : bool := match c with Fk _ _ => false | _ => true end.

(** ** The new statement cpT A T = cpT B T at M, from the quoted A = B at N, T and M. *)
Definition newS (r t m : Combination) : Combination :=
  let s := dqT r in let T := dqT t in
  Fk (Fk (cpT (L (L s)) T) (cpT (R (L s)) T)) (dqT m).

Definition newS_prog : Combination := Eval cbv -[dqP get_l get_r] in to_tree (star "r" (star "t" (star "m"
  (star "s" (star "T" (star "M"
     (fk (fk (cpTt (Val get_l @@ (Val get_l @@ Ref "s")) (Ref "T")) (cpTt (Val get_r @@ (Val get_l @@ Ref "s")) (Ref "T")))
         (Ref "M"))))
   @@ (Val dqP @@ Ref "r") @@ (Val dqP @@ Ref "t") @@ (Val dqP @@ Ref "m"))))).

Lemma newS_ok : forall r t m, newS_prog @ r @r t @r m ==> newS r t m.
Proof.
  intros r t m. unfold newS. pose proof (dqP_ok r) as D1. pose proof (dqP_ok t) as D2. pose proof (dqP_ok m) as D3.
  set (s := dqT r) in *. set (T := dqT t) in *.
  pose proof (get_l_spec s) as A1. pose proof (get_l_spec (L s)) as A2. pose proof (get_r_spec (L s)) as A3.
  unfold newS_prog, cpT. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Local Opaque newS_prog.

(** Inside nested stars, an opaque program applied to bare bound variables
    is eta-reduced to a term whose head star must inspect; each argument is
    wrapped in I to keep the head opaque. *)

(** ** The conditions of rule 8, and the new type when they hold. *)
Definition condE (r t m : Combination) : Combination :=
  if nofk (R (dqT r)) && nofk (dqT m) && instOK (dqT t) (R (dqT r)) (dqT m)
  then Sm ('label[Fk prf_nm (qT (newS r t m))]) else Lf.

Definition condP : Combination := Eval cbv -[newS_prog instOKP qP dqP get_r prf_nm] in to_tree (star "r" (star "t" (star "m"
  (case3 (Val get_r @@ (Val dqP @@ Ref "r"))
     (case3 (Val dqP @@ Ref "m")
        (Val instOKP @@ fk (Val dqP @@ Ref "t") (fk (Val get_r @@ (Val dqP @@ Ref "r")) (Val dqP @@ Ref "m"))
           @@ sm (BigStep.updates.lab (fk (Val prf_nm) (Val qP @@ (Val newS_prog @@ (Val 'I @@ Ref "r") @@ (Val 'I @@ Ref "t") @@ (Val 'I @@ Ref "m"))))) @@ Val Lf)
        "u1" (Val instOKP @@ fk (Val dqP @@ Ref "t") (fk (Val get_r @@ (Val dqP @@ Ref "r")) (Val dqP @@ Ref "m"))
           @@ sm (BigStep.updates.lab (fk (Val prf_nm) (Val qP @@ (Val newS_prog @@ (Val 'I @@ Ref "r") @@ (Val 'I @@ Ref "t") @@ (Val 'I @@ Ref "m"))))) @@ Val Lf)
        "x1" "y1" (Val Lf))
     "u0"
     (case3 (Val dqP @@ Ref "m")
        (Val instOKP @@ fk (Val dqP @@ Ref "t") (fk (Val get_r @@ (Val dqP @@ Ref "r")) (Val dqP @@ Ref "m"))
           @@ sm (BigStep.updates.lab (fk (Val prf_nm) (Val qP @@ (Val newS_prog @@ (Val 'I @@ Ref "r") @@ (Val 'I @@ Ref "t") @@ (Val 'I @@ Ref "m"))))) @@ Val Lf)
        "u1" (Val instOKP @@ fk (Val dqP @@ Ref "t") (fk (Val get_r @@ (Val dqP @@ Ref "r")) (Val dqP @@ Ref "m"))
           @@ sm (BigStep.updates.lab (fk (Val prf_nm) (Val qP @@ (Val newS_prog @@ (Val 'I @@ Ref "r") @@ (Val 'I @@ Ref "t") @@ (Val 'I @@ Ref "m"))))) @@ Val Lf)
        "x1" "y1" (Val Lf))
     "x0" "y0" (Val Lf))))).

Lemma condP_ok : forall r t m, condP @ r @r t @r m ==> condE r t m.
Proof.
  intros r t m. unfold condE.
  pose proof (dqP_ok r) as D1. pose proof (dqP_ok t) as D2. pose proof (dqP_ok m) as D3.
  pose proof (get_r_spec (dqT r)) as G. pose proof (newS_ok r t m) as NS. pose proof (qP_ok (newS r t m)) as Q.
  pose proof (instOKP_ok (dqT t) (R (dqT r)) (dqT m)) as I.
  destruct (appl_inv _ _ _ _ NS) as [n2 [NS1 NS2]]. destruct (appl_inv _ _ _ _ NS1) as [n1 [NS3 NS4]].
  set (N := R (dqT r)) in *. set (M := dqT m) in *.
  destruct N as [|u|a b]; destruct M as [|v|c d]; cbn [nofk andb];
  try (unfold condP; evaluate2; repeat first [eassumption | progress evaluate2]; fail);
  destruct (instOK (dqT t) _ _); cbn [bT] in I;
  unfold condP; evaluate2; repeat first [exact NS3 | exact NS4 | exact NS2 | exact Q | eassumption | progress evaluate2].
Qed.
Local Opaque condP.

(** ** Reading a pair type: pu1P @ (A '* B) = A's right-right part (PU1), pu2P likewise for B. *)
Definition pu1P : Combination := Eval cbv -[get_r get_l get_s] in to_tree
  (star "U" (Val get_r @@ (Val get_r @@ (Val get_s @@ (Val get_l @@ Ref "U"))))).
Definition pu2P : Combination := Eval cbv -[get_r] in to_tree (star "U" (Val get_r @@ (Val get_r @@ Ref "U"))).
Definition r3P : Combination := Eval cbv -[get_r] in to_tree (star "U" (R3 (Ref "U"))).

Lemma pu1P_ok : forall U, pu1P @ U ==> PU1 U.
Proof.
  intros U. unfold PU1. set (P := match L U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (L U)) as A2. fold P in A2.
  pose proof (get_r_spec P) as A3. pose proof (get_r_spec (R P)) as A4.
  unfold pu1P. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Lemma pu2P_ok : forall U, pu2P @ U ==> PU2 U.
Proof.
  intros U. unfold PU2. pose proof (get_r_spec U) as A1. pose proof (get_r_spec (R U)) as A2.
  unfold pu2P. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Lemma r3P_ok : forall U, r3P @ U ==> R3c U.
Proof.
  intros U. unfold R3c. pose proof (get_r_spec U) as A1. pose proof (get_r_spec (R U)) as A2.
  pose proof (get_r_spec (R (R U))) as A3.
  unfold r3P. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Local Opaque pu1P pu2P r3P.

(** ** The eliminator: at U = label[Fk prf_nm r] '* (qT T '* qT M), the conditions decide. *)
Definition inst_elim : Combination := Eval cbv -[equal condP qP dqP pu1P pu2P r3P prf_nm] in to_tree
  (star "n" (star "a" (star "U"
    (star "r" (star "t" (star "m"
      (Val equal @@ (BigStep.updates.lab (fk (Val prf_nm) (Ref "r"))
                       ''* ((Val qP @@ (Val dqP @@ Ref "t")) ''* (Val qP @@ (Val dqP @@ Ref "m"))))
         @@ Ref "U"
         @@ (Val condP @@ (Val 'I @@ Ref "r") @@ (Val 'I @@ Ref "t") @@ (Val 'I @@ Ref "m"))
         @@ Val Lf)))
     @@ (Val r3P @@ (Val pu1P @@ Ref "U"))
     @@ (Val pu1P @@ (Val pu2P @@ Ref "U"))
     @@ (Val pu2P @@ (Val pu2P @@ Ref "U")))))).

Definition instE (U : Combination) : Combination :=
  let r := R3c (PU1 U) in let t := PU1 (PU2 U) in let m := PU2 (PU2 U) in
  if combination_eq_dec ('label[Fk prf_nm r] '* (qT (dqT t) '* qT (dqT m))) U then condE r t m else Lf.

Lemma inst_elim_ok : forall n a U, inst_elim @ n @r a @r U ==> instE U.
Proof.
  intros n a U. unfold instE.
  pose proof (pu1P_ok U) as P1. pose proof (pu2P_ok U) as P2.
  pose proof (pu1P_ok (PU2 U)) as P3. pose proof (pu2P_ok (PU2 U)) as P4.
  pose proof (r3P_ok (PU1 U)) as P5.
  set (r := R3c (PU1 U)) in *. set (t := PU1 (PU2 U)) in *. set (m := PU2 (PU2 U)) in *.
  pose proof (condP_ok r t m) as C.
  destruct (appl_inv _ _ _ _ C) as [c2 [C1 C2]]. destruct (appl_inv _ _ _ _ C1) as [c1 [C3 C4]].
  pose proof (dqP_ok t) as D1. pose proof (dqP_ok m) as D2.
  pose proof (qP_ok (dqT t)) as Q1. pose proof (qP_ok (dqT m)) as Q2.
  pose proof (equal_bt ('label[Fk prf_nm r] '* (qT (dqT t) '* qT (dqT m))) U) as E.
  destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  destruct (combination_eq_dec _ _); cbn [bt] in E2;
  unfold inst_elim; evaluate2; repeat first [exact C3 | exact C4 | exact C2 | eassumption | progress evaluate2].
Qed.
Local Opaque inst_elim.

(** ** The carrier: (tagged[K1 x, Fk prf_nm r], (t, m)) |-> tagged[K1 (Xin x t m), Fk prf_nm (qT (newS r t m))],
    where Xin x t m is the quoted certificate Fk (tg 8) (Fk C1 (Fk T M)) when x, t, m quote C1, T, M. *)
Definition Xin (x t m : Combination) : Combination := Fk (Fk (tg 8) (Fk (Fk x (Fk (Fk t m) Lf)) Lf)) Lf.
Lemma Xin_q : forall C1 T M, Xin (qT C1) (qT T) (qT M) = qT (Fk (tg 8) (Fk C1 (Fk T M))).
Proof. reflexivity. Qed.

Definition instc : Combination := Eval cbv -[newS_prog qP get_r prf_nm] in to_tree (star "v"
  (star "p" (star "w"
     (BigStep.updates.tagger_t (fk (Val prf_nm) (Val qP @@ (Val newS_prog @@ R4 (Ref "p") @@ (Val 'fst @@ Ref "w") @@ (Val 'snd @@ Ref "w"))))
        @@ fk (Val Lf) (fk (fk (Val (tg 8)) (fk (fk (Ref "p" @@ Val Lf) (fk (fk (Val 'fst @@ Ref "w") (Val 'snd @@ Ref "w")) (Val Lf))) (Val Lf))) (Val Lf))))
   @@ (Val 'fst @@ Ref "v") @@ (Val 'snd @@ Ref "v"))).

Lemma instc_eval : forall x r t m,
  instc @ ('tagged['K1 x, Fk prf_nm r] '* (t '* m)) ==> 'tagged['K1 (Xin x t m), Fk prf_nm (qT (newS r t m))].
Proof.
  intros x r t m.
  pose proof (fst_pair ('tagged['K1 x, Fk prf_nm r]) (t '* m)) as F1.
  pose proof (snd_pair ('tagged['K1 x, Fk prf_nm r]) (t '* m)) as F2.
  pose proof (fst_pair t m) as F3. pose proof (snd_pair t m) as F4.
  pose proof (get_r_spec ('tagged['K1 x, Fk prf_nm r])) as G1; cbn [R] in G1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk prf_nm r)])) as G2; cbn [R] in G2.
  pose proof (get_r_spec ('K1 (Fk prf_nm r))) as G3; cbn [R] in G3.
  pose proof (get_r_spec (Fk prf_nm r)) as G4; cbn [R] in G4.
  pose proof (newS_ok r t m) as NS. pose proof (qP_ok (newS r t m)) as Q.
  destruct (appl_inv _ _ _ _ NS) as [n2 [NS1 NS2]]. destruct (appl_inv _ _ _ _ NS1) as [n1 [NS3 NS4]].
  unfold instc, Xin. evaluate2; repeat first [exact NS3 | exact NS4 | exact NS2 | exact Q | eassumption | progress evaluate2].
Qed.

Definition inst_nm : Combination := Nat.iter 62 Sm Lf.
Definition D_inst : Combination := guard1 instc '* inst_elim.
Definition inst_prf : Combination := 'tagged[instc, inst_nm].

Lemma instc_concrete : concreteb instc = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Rule 8 of chkL, as used by the guard of the new proof type. *)
Lemma chk_inst : forall C1 A B N T M, chkL C1 = Some (Fk (Fk A B) N) -> nofk N = true -> nofk M = true ->
  instOK T N M = true -> chkL (Fk (tg 8) (Fk C1 (Fk T M))) = Some (Fk (Fk (cpT A T) (cpT B T)) M).
Proof.
  intros C1 A B N T M H1 HN HM HI.
  replace (tg 8) with (Sm (Sm (Sm (Sm (Sm (Sm (Sm (Sm Lf)))))))) by reflexivity.
  cbn [chkL]. rewrite H1.
  destruct N as [|u|a b]; [| |discriminate]; (destruct M as [|v|c d]; [| |discriminate]); rewrite HI; reflexivity.
Qed.

Lemma tag_of_nofk : forall a b, nofk b = true -> tag_of (Fk a b) = None.
Proof.
  intros a [|b|b1 b2] H; [| |discriminate]; unfold tag_of;
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.
Lemma label_pair_nofk : forall a b, nofk b = true -> label_pair a b = false.
Proof.
  intros a [|b|b1 b2] H; [| |discriminate]; unfold label_pair;
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.
Lemma nofk_qT : forall M, nofk M = true -> nofk (qT M) = true.
Proof. intros [|u|a b] H; [reflexivity|reflexivity|discriminate]. Qed.

(** ** The declaration is sound, at any ontology that declares the proof family *)
Section Inst.
Variable O : Combination.
Hypothesis HO : forall r D, O @ Fk prf_nm r @r tp O ==> Sm D -> D = D_prf r.
Hypothesis HA : forall r, O @ Fk prf_nm r @r tp O ==> Sm (D_prf r).
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Theorem inst_decl_sound : decl_sound O inst_nm D_inst.
Proof using HO HA.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec instc C)) as E.
  destruct (combination_eq_dec instc C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact instc_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (inst_elim_ok _ _ U)) as EU.
  unfold instE in EU. set (r := R3c (PU1 U)) in *. set (t := PU1 (PU2 U)) in *. set (m := PU2 (PU2 U)) in *.
  destruct (combination_eq_dec _ U) as [HU|]; [|discriminate].
  unfold condE in EU. set (ns := newS r t m) in EU.
  destruct (nofk (R (dqT r))) eqn:HN; [|discriminate].
  destruct (nofk (dqT m)) eqn:HM; [|discriminate].
  destruct (instOK (dqT t) (R (dqT r)) (dqT m)) eqn:HI; [|discriminate].
  cbn [andb] in EU. assert (EV : V = 'label[Fk prf_nm (qT ns)]) by congruence. subst V. clear EU.
  rewrite <- HU in Hv. destruct (pair_type_inv O v _ _ Hv) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (pair_type_inv O v2 _ _ Hv2) as [w1 [w2 [-> [Hw1 Hw2]]]].
  apply quoted_values_forced in Hw1. apply quoted_values_forced in Hw2. subst w1 w2.
  destruct (proof_inv O HO v1 r Hv1) as [x [X [A [B [N [-> [Hx [Ec Er]]]]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (instc_eval x r (qT (dqT t)) (qT (dqT m)))) as ->.
  set (T := dqT t) in *. set (M := dqT m) in *.
  rewrite Er in HN, HI. cbn [R] in HN, HI.
  assert (ES1 : ns = Fk (Fk (cpT A T) (cpT B T)) M) by (unfold ns, newS; fold T M; rewrite Er; reflexivity).
  assert (ES2 : newS r (qT T) (qT M) = Fk (Fk (cpT A T) (cpT B T)) M)
    by (unfold newS; rewrite !dqT_qT, Er; reflexivity).
  rewrite ES1, ES2.
  destruct (accepted_fork X _ Ec) as [a1 [b1 [c1 ->]]].
  destruct (type_Fk_inv O _ _ _ Hx) as [[n' E']|[y [z [-> [_ [_ [_ _]]]]]]]; [discriminate|].
  set (X' := Xin (Fk (Fk a1 b1) c1) (qT T) (qT M)).
  assert (Hg2 : pgF (qT (Fk (Fk (cpT A T) (cpT B T)) M)) ('K1 X') = 'K).
  { cbn [pgF].
    replace (dqT X') with (Fk (tg 8) (Fk (dqT (Fk (Fk a1 b1) c1)) (Fk (dqT (qT T)) (dqT (qT M))))) by reflexivity.
    rewrite !dqT_qT. rewrite (chk_inst _ _ _ _ _ _ Ec HN HM HI). cbn [optS].
    destruct (combination_eq_dec _ _) as [|n]; [reflexivity|contradiction]. }
  pose proof (nofk_qT M HM) as HqM.
  apply (infer_tag O _ _ ('K1 X') (D_prf (qT (Fk (Fk (cpT A T) (cpT B T)) M))));
    [ |apply HA|].
  - unfold Xin, X'.
    apply infer_fork with (U1 := Lf) (U2 := Fk (Fk (tg 8) (Fk (Fk (Fk (Fk a1 b1) c1) (Fk (Fk (qT T) (qT M)) Lf)) Lf)) Lf);
      [reflexivity|apply infer_leaf| |reflexivity].
    apply infer_fork with (U1 := Fk (tg 8) (Fk (Fk (Fk (Fk a1 b1) c1) (Fk (Fk (qT T) (qT M)) Lf)) Lf)) (U2 := Lf);
      [reflexivity| |apply infer_leaf|reflexivity].
    apply infer_fork with (U1 := tg 8) (U2 := Fk (Fk (Fk (Fk a1 b1) c1) (Fk (Fk (qT T) (qT M)) Lf)) Lf); [reflexivity| | |reflexivity].
    + apply concrete_is_self_typed; reflexivity.
    + apply infer_fork with (U1 := Fk (Fk (Fk a1 b1) c1) (Fk (Fk (qT T) (qT M)) Lf)) (U2 := Lf); [reflexivity| |apply infer_leaf|reflexivity].
      apply infer_fork with (U1 := Fk (Fk a1 b1) c1) (U2 := Fk (Fk (qT T) (qT M)) Lf); [reflexivity|exact Hx| |reflexivity].
      apply infer_fork with (U1 := Fk (qT T) (qT M)) (U2 := Lf); [reflexivity| |apply infer_leaf|reflexivity].
      apply infer_fork with (U1 := qT T) (U2 := qT M);
        [apply tag_of_nofk, HqM|apply concrete_is_self_typed, qT_concrete|apply concrete_is_self_typed, qT_concrete|apply label_pair_nofk, HqM].
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prf_guard_ok (qT (Fk (Fk (cpT A T) (cpT B T)) M)) ('K1 X')) as G. rewrite Hg2 in G. exact G.
Qed.
End Inst.

(** ** An ontology with the family and inst *)
Definition O_inst : Combination := alt prf_entry (rows [(inst_nm, D_inst)]).

Lemma O_inst_prf : forall r, O_inst @ Fk prf_nm r @r tp O_inst ==> Sm (D_prf r).
Proof.
  intros r; unfold O_inst; apply alt_some; [apply prf_entry_hit|].
  pose proof (rows_spec [(inst_nm, D_inst)] (Fk prf_nm r) Lf) as Rr.
  destruct (appl_inv _ _ _ _ Rr) as [p [Hp _]]. eexists; exact Hp.
Qed.

Lemma O_inst_inst : O_inst @ inst_nm @r tp O_inst ==> Sm D_inst.
Proof.
  unfold O_inst; apply alt_none; [apply prf_entry_miss; reflexivity|].
  pose proof (rows_spec [(inst_nm, D_inst)] inst_nm (tp O_inst)) as Rr. cbn [lookup] in Rr.
  destruct (combination_eq_dec inst_nm inst_nm) as [_|n]; [exact Rr|contradiction].
Qed.

Lemma O_inst_inv : forall n D, O_inst @ n @r tp O_inst ==> Sm D ->
  (exists r, n = Fk prf_nm r /\ D = D_prf r) \/ (n = inst_nm /\ D = D_inst).
Proof.
  intros n D H; unfold O_inst in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - inversion E; subst; left; eapply prf_entry_inv; exact H1.
  - right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E. cbn [lookup] in E.
    destruct (combination_eq_dec inst_nm n) as [<-|]; cbn [opt] in E; [inversion E; auto|discriminate].
Qed.

Lemma O_inst_HO : forall r D, O_inst @ Fk prf_nm r @r tp O_inst ==> Sm D -> D = D_prf r.
Proof.
  intros r D H. destruct (O_inst_inv _ _ H) as [[r' [E ->]]|[E _]]; [injection E as <-; reflexivity|discriminate].
Qed.

Theorem O_inst_sound : ontology_sound O_inst.
Proof.
  intros n D H. destruct (O_inst_inv n D H) as [[r [-> ->]]|[-> ->]].
  - apply prf_decl_sound.
  - apply inst_decl_sound; [exact O_inst_HO|exact O_inst_prf].
Qed.

(** ** The type of inst: from Proof[A = B at N] '* (qT T '* qT M) to Proof[cpT A T = cpT B T at M]. *)
Lemma inst_elim_at : forall A B N T M,
  instE (Proof (Fk (Fk A B) N) '* (qT T '* qT M)) =
  if nofk N && nofk M && instOK T N M then Sm (Proof (Fk (Fk (cpT A T) (cpT B T)) M)) else Lf.
Proof.
  intros A B N T M. unfold instE, PU1, PU2, R3c, Proof, prf_name. cbn [L R]. rewrite !dqT_qT.
  destruct (combination_eq_dec _ _) as [_|n]; [|contradiction].
  unfold condE, newS. rewrite !dqT_qT. cbn [L R]. reflexivity.
Qed.

Theorem inst_type : forall A B N T M, nofk N = true -> nofk M = true -> instOK T N M = true ->
  tp O_inst @ 'label[inst_nm] @r (Proof (Fk (Fk A B) N) '* (qT T '* qT M)) ==> Sm (Proof (Fk (Fk (cpT A T) (cpT B T)) M)).
Proof.
  intros A B N T M HN HM HI. eapply tp_abs; [exact O_inst_inst|]. apply elim_of_fwd.
  pose proof (inst_elim_ok inst_nm (tp O_inst) (Proof (Fk (Fk A B) N) '* (qT T '* qT M))) as E.
  rewrite inst_elim_at, HN, HM, HI in E. exact E.
Qed.

(** A bad instance is refused: whenever instOK fails, there is no type. *)
Theorem inst_refuses : forall A B N T M, instOK T N M = false ->
  tp O_inst @ 'label[inst_nm] @r (Proof (Fk (Fk A B) N) '* (qT T '* qT M)) ==> Lf.
Proof.
  intros A B N T M HI. eapply tp_abs; [exact O_inst_inst|]. apply elim_of_fwd.
  pose proof (inst_elim_ok inst_nm (tp O_inst) (Proof (Fk (Fk A B) N) '* (qT T '* qT M))) as E.
  rewrite inst_elim_at, HI, andb_false_r in E. exact E.
Qed.

Lemma inst_typed : infer O_inst @ inst_prf ==> Sm ('label[inst_nm]).
Proof.
  apply (infer_tag O_inst instc inst_nm instc D_inst); [apply concrete_is_self_typed, instc_concrete|exact O_inst_inst|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec instc instc) as G. destruct (combination_eq_dec instc instc); [exact G|contradiction].
Qed.

(** ** Example: rev (rev xs) = xs, instantiated at xs := nil, at the empty signature. *)
Definition T_nil : Combination := Fk nilT Lf.
Definition M_nil : Combination := sigTup [].
Definition S_inst : Combination := Fk (Fk (cpT (rev1 (rev1 P0)) T_nil) (cpT P0 T_nil)) M_nil.

(** A number where the signature has a list: zero for xs. *)
Definition T_zero : Combination := Fk Lf Lf.
Theorem inst_bad_refused :
  tp O_inst @ 'label[inst_nm] @r (Proof S_revrev '* (qT T_zero '* qT M_nil)) ==> Lf.
Proof. apply inst_refuses. vm_compute. reflexivity. Qed.

Lemma p_revrev_typed_inst : infer O_inst @ p_revrev ==> Sm (Proof S_revrev).
Proof.
  apply (infer_tag O_inst ('K1 (qT s_revrev)) (prf_name S_revrev) ('K1 (qT s_revrev)) (D_prf (qT S_revrev))).
  - apply concrete_is_self_typed, s_revrev_concrete.
  - apply O_inst_prf.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prf_guard_ok (qT S_revrev) ('K1 (qT s_revrev))) as G.
    replace (pgF (qT S_revrev) ('K1 (qT s_revrev))) with 'K in G by (vm_compute; reflexivity). exact G.
Qed.

Lemma inst_rev_rev_eval : inst_prf @ (p_revrev '* (qT T_nil '* qT M_nil)) ==>
  'tagged['K1 (Xin (qT s_revrev) (qT T_nil) (qT M_nil)), Fk prf_nm (qT (newS (qT S_revrev) (qT T_nil) (qT M_nil)))].
Proof. unfold inst_prf, p_revrev, prf_name. apply tagged_eval, instc_eval. Qed.

Theorem inst_rev_rev : exists w,
  inst_prf @ (p_revrev '* (qT T_nil '* qT M_nil)) ==> w /\ infer O_inst @ w ==> Sm (Proof S_inst).
Proof.
  eexists. split; [exact inst_rev_rev_eval|].
  eapply (tp_sound O_inst O_inst_sound);
    [apply inst_typed
    |apply pair_typed; [exact p_revrev_typed_inst|apply pair_typed; apply concrete_is_self_typed, qT_concrete]
    | |exact inst_rev_rev_eval].
  unfold S_revrev, S_inst. apply inst_type; vm_compute; reflexivity.
Qed.

(** One Print Assumptions on the tuple of the main results (each separate one costs about 100 s). *)
Definition r71_results := (O_inst_sound, inst_decl_sound, inst_type, inst_refuses, inst_bad_refused,
  inst_rev_rev, quoted_values_forced).
Print Assumptions r71_results.
