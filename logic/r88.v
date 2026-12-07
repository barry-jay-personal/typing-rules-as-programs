(** * r88 (2026-12-04): list induction and instances over the boolean proof family.
    r67's induction rule and r71's instance rule, re-targeted at r87's family
    ProofB (name 90) and the boolean checker chkB: induction (name 93) checks
    the parameters with indBTs (r75's indBP) and builds a certificate for
    chkB's rule 10; instances (name 94) check the sorts with instOKB (r75's
    instOKBP) and build a certificate for chkB's rule 8.  Both declarations
    are proved sound at any ontology that declares the family. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r63 r64 r65 r66 r67 r71
  r73 r74 r75 r76 r77 r82 r87.
Open Scope string_scope.

Local Notation L := BigStep.functions.left_of.
Local Notation R := BigStep.functions.right_of.

Local Opaque qP dqP get_l get_r get_s equal chkBP get_par swn_prog trn_prog indBP prsLP mapcpP instOKBP
  newS_prog pu1P pu2P r3P.

(** ** List induction *)
Definition indSB (r1 r2 : Combination) : option Combination :=
  let s1 := dqT r1 in let s2 := dqT r2 in
  let f := L (L (L (L s1))) in let G := L (L (R (L s1))) in let ps := R (L (R (L s1))) in
  let Lx := R (stp (R s1)) in let H := L (L (R (L s2))) in
  if indBTs ps then
    if combination_eq_dec (baseL f G ps Lx) s1 then
      if combination_eq_dec (stepL f H ps Lx) s2 then
        Some (Fk (qT (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (R s1))) (qT (Fk f (Fk G (Fk H ps)))))
      else None else None else None.

Definition ind_progB : Combination := Eval cbv -[qP dqP get_l get_r get_s equal indBP prsLP mapcpP] in
  to_tree (star "r1" (star "r2"
  (star "s1" (star "s2"
     (Val indBP @@ fk (sm (Val Lf)) pst
        @@ (Val equal @@ baseLt @@ Ref "s1"
              @@ (Val equal @@ stepLt @@ Ref "s2"
                    @@ sm (fk (Val qP @@ conclt) (Val qP @@ prmt))
                    @@ Val Lf)
              @@ Val Lf)
        @@ Val Lf))
   @@ (Val dqP @@ Ref "r1") @@ (Val dqP @@ Ref "r2")))).

Lemma ind_okB : forall r1 r2, ind_progB @ r1 @r r2 ==> opt (indSB r1 r2).
Proof.
  intros r1 r2. unfold indSB. pose proof (dqP_ok r1) as D1. pose proof (dqP_ok r2) as D2.
  set (s1 := dqT r1) in *. set (s2 := dqT r2) in *. cbv zeta.
  set (f := L (L (L (L s1)))). set (G := L (L (R (L s1)))). set (ps := R (L (R (L s1)))).
  set (Lx := R (stp (R s1))). set (H := L (L (R (L s2)))).
  pose proof (equal_bt (baseL f G ps Lx) s1) as E1. destruct (appl_inv _ _ _ _ E1) as [w1 [E1a E1b]].
  pose proof (equal_bt (stepL f H ps Lx) s2) as E2. destruct (appl_inv _ _ _ _ E2) as [w2 [E2a E2b]].
  pose proof (indBP_ok ps) as I.
  pose proof (qP_ok (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (R s1))) as Q1.
  pose proof (qP_ok (Fk f (Fk G (Fk H ps)))) as Q2.
  pose proof (prsLP_ok Lx (tg 1)) as P1. pose proof (prsLP_ok Lx (tg 2)) as P2.
  pose proof (mapcpP_ok ps (Fk Pr1 (prsLt (tg 2) Lx))) as M.
  pose proof (get_s_spec (R s1)) as S0.
  destruct (indBTs ps); destruct (combination_eq_dec _ s1); destruct (combination_eq_dec _ s2);
  cbn [bt bT opt] in *;
  unfold ind_progB; evaluate2;
  repeat first [eassumption | apply get_l_spec | apply get_r_spec | progress evaluate2].
Qed.
Local Opaque ind_progB.

Lemma indSB_spec : forall r1 r2 m, indSB r1 r2 = Some m -> exists f G H ps Lx,
  dqT r1 = baseL f G ps Lx /\ dqT r2 = stepL f H ps Lx /\ indBTs ps = true /\
  m = Fk (qT (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (Sm (Fk (Sm Lf) Lx)))) (qT (Fk f (Fk G (Fk H ps)))).
Proof.
  intros r1 r2 m E. unfold indSB in E. cbv zeta in E.
  destruct (indBTs _) eqn:Hi; [|discriminate].
  destruct (combination_eq_dec (baseL _ _ _ _) (dqT r1)) as [e1|]; [|discriminate].
  destruct (combination_eq_dec (stepL _ _ _ _) (dqT r2)) as [e2|]; [|discriminate].
  injection E as <-.
  set (Lx := R (stp (R (dqT r1)))) in *.
  assert (ER : R (dqT r1) = Sm (Fk (Sm Lf) Lx)) by (rewrite <- e1 at 1; reflexivity).
  rewrite ER. do 5 eexists. split; [symmetry; exact e1|]. split; [symmetry; exact e2|].
  split; [exact Hi|]. reflexivity.
Qed.

Lemma indSB_hit : forall f G H ps Lx, indBTs ps = true ->
  indSB (qT (baseL f G ps Lx)) (qT (stepL f H ps Lx)) =
  Some (Fk (qT (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (Sm (Fk (Sm Lf) Lx)))) (qT (Fk f (Fk G (Fk H ps))))).
Proof.
  intros f G H ps Lx Hi. unfold indSB. rewrite !dqT_qT. cbv zeta.
  change (L (L (L (L (baseL f G ps Lx))))) with f.
  change (L (L (R (L (baseL f G ps Lx))))) with G.
  change (R (L (R (L (baseL f G ps Lx))))) with ps.
  change (R (stp (R (baseL f G ps Lx)))) with Lx.
  change (L (L (R (L (stepL f H ps Lx))))) with H.
  change (R (baseL f G ps Lx)) with (Sm (Fk (Sm Lf) Lx)).
  rewrite Hi.
  destruct (combination_eq_dec (baseL f G ps Lx) (baseL f G ps Lx)) as [_|n]; [|contradiction].
  destruct (combination_eq_dec (stepL f H ps Lx) (stepL f H ps Lx)) as [_|n]; [|contradiction].
  reflexivity.
Qed.

(** Rule 10 of chkB. *)
Lemma chk_indB : forall C1 C2 f G H ps Lx,
  chkB C1 = Some (baseL f G ps Lx) -> chkB C2 = Some (stepL f H ps Lx) -> indBTs ps = true ->
  chkB (Fk (tg 10) (Fk (Fk C1 C2) (Fk f (Fk G (Fk H ps))))) =
  Some (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (Sm (Fk (Sm Lf) Lx))).
Proof.
  intros C1 C2 f G H ps Lx H1 H2 Hi. replace (tg 10) with (Sm (Sm (Sm (Sm (Sm (Sm (Sm (Sm (Sm (Sm Lf)))))))))) by reflexivity.
  cbn [chkB]. rewrite H1.
  unfold baseL at 1. rewrite H2, Hi. unfold ceqT. fold (baseL f G ps Lx).
  repeat match goal with |- context [combination_eq_dec ?a ?a] =>
    destruct (combination_eq_dec a a) as [_|n]; [|contradiction] end.
  reflexivity.
Qed.

Definition indcB : Combination := Eval cbv -[ind_progB get_r get_l pB_nm] in to_tree (star "v"
  (star "p" (star "q"
     (''onStem1 (star "m" (BigStep.updates.tagger_t (fk (Val pB_nm) (Val get_l @@ Ref "m"))
          @@ fk (Val Lf) (fk (fk (Val (tg 10)) (fk (fk (fk (fk (Ref "p" @@ Val Lf) (Ref "q" @@ Val Lf)) (Val Lf)) (Val get_r @@ Ref "m")) (Val Lf))) (Val Lf))))
       @@ (Val ind_progB @@ R4 (Ref "p") @@ R4 (Ref "q"))))
   @@ (Val 'fst @@ Ref "v") @@ (Val 'snd @@ Ref "v"))).

Lemma indcB_eval : forall x1 r1 x2 r2 nm q, indSB r1 r2 = Some (Fk nm q) ->
  indcB @ ('tagged['K1 x1, Fk pB_nm r1] '* 'tagged['K1 x2, Fk pB_nm r2]) ==> 'tagged['K1 (Xind x1 x2 q), Fk pB_nm nm].
Proof.
  intros x1 r1 x2 r2 nm q H.
  pose proof (fst_pair ('tagged['K1 x1, Fk pB_nm r1]) ('tagged['K1 x2, Fk pB_nm r2])) as F1.
  pose proof (snd_pair ('tagged['K1 x1, Fk pB_nm r1]) ('tagged['K1 x2, Fk pB_nm r2])) as F2.
  pose proof (ind_okB r1 r2) as T. rewrite H in T. cbn [opt] in T. destruct (appl_inv _ _ _ _ T) as [t0 [T1 T2]].
  pose proof (get_r_spec ('tagged['K1 x1, Fk pB_nm r1])) as G1; cbn [R] in G1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk pB_nm r1)])) as G2; cbn [R] in G2.
  pose proof (get_r_spec ('K1 (Fk pB_nm r1))) as G3; cbn [R] in G3.
  pose proof (get_r_spec (Fk pB_nm r1)) as G4; cbn [R] in G4.
  pose proof (get_r_spec ('tagged['K1 x2, Fk pB_nm r2])) as H1; cbn [R] in H1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk pB_nm r2)])) as H2; cbn [R] in H2.
  pose proof (get_r_spec ('K1 (Fk pB_nm r2))) as H3; cbn [R] in H3.
  pose proof (get_r_spec (Fk pB_nm r2)) as H4; cbn [R] in H4.
  pose proof (get_l_spec (Fk nm q)) as K1; cbn [L] in K1.
  pose proof (get_r_spec (Fk nm q)) as K2; cbn [R] in K2.
  unfold indcB, Xind. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Definition ind_elimB : Combination := Eval cbv -[equal ind_progB get_r get_l get_s pB_nm] in to_tree
  (star "n" (star "a" (star "U"
    (star "r1" (star "r2" (star "t"
      (Val equal @@ Ref "U" @@ (BigStep.updates.lab (fk (Val pB_nm) (Ref "r1")) ''* BigStep.updates.lab (fk (Val pB_nm) (Ref "r2")))
         @@ (''onStem1 (star "m" (sm (BigStep.updates.lab (fk (Val pB_nm) (Val get_l @@ Ref "m"))))) @@ Ref "t")
         @@ Val Lf)))
     @@ XU1 @@ XU2 @@ (Val ind_progB @@ XU1 @@ XU2))))).

Definition indEB (U : Combination) : Combination :=
  let r1 := R3c (PU1 U) in let r2 := R3c (PU2 U) in
  if combination_eq_dec U ('label[Fk pB_nm r1] '* 'label[Fk pB_nm r2])
  then match indSB r1 r2 with Some m => Sm ('label[Fk pB_nm (L m)]) | None => Lf end
  else Lf.

Lemma ind_elimB_ok : forall n a U, ind_elimB @ n @r a @r U ==> indEB U.
Proof.
  intros n a U. unfold indEB, PU1, PU2, R3c.
  set (P := match L U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (L U)) as A2. fold P in A2.
  pose proof (get_r_spec P) as A3. pose proof (get_r_spec (R P)) as A4.
  pose proof (get_r_spec (R (R P))) as A5. pose proof (get_r_spec (R (R (R P)))) as A6.
  pose proof (get_r_spec (R (R (R (R P))))) as A7.
  pose proof (get_r_spec U) as B3. pose proof (get_r_spec (R U)) as B4.
  pose proof (get_r_spec (R (R U))) as B5. pose proof (get_r_spec (R (R (R U)))) as B6.
  pose proof (get_r_spec (R (R (R (R U))))) as B7.
  set (r1 := R (R (R (R (R P))))). set (r2 := R (R (R (R (R U))))).
  pose proof (ind_okB r1 r2) as T. destruct (appl_inv _ _ _ _ T) as [t0 [T1 T2]].
  pose proof (equal_bt U ('label[Fk pB_nm r1] '* 'label[Fk pB_nm r2])) as E.
  destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  destruct (combination_eq_dec _ _); cbn [bt] in E2;
  destruct (indSB r1 r2) as [m|] eqn:Et; cbn [opt] in T2 |- *;
  [pose proof (get_l_spec m) as GL|..];
  unfold ind_elimB; evaluate2; repeat first [eassumption | apply get_l_spec | progress cbn [opt] | progress evaluate2].
Qed.
Local Opaque ind_elimB.

Definition indB_nm : Combination := Nat.iter 93 Sm Lf.
Definition D_indB : Combination := guard1 indcB '* ind_elimB.
Definition indB_prf : Combination := 'tagged[indcB, indB_nm].

Lemma indcB_concrete : concreteb indcB = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Instances *)
Definition condEB (r t m : Combination) : Combination :=
  if nofk (R (dqT r)) && nofk (dqT m) && instOKB (dqT t) (R (dqT r)) (dqT m)
  then Sm ('label[Fk pB_nm (qT (newS r t m))]) else Lf.

Definition condPB : Combination := Eval cbv -[newS_prog instOKBP qP dqP get_r pB_nm] in to_tree (star "r" (star "t" (star "m"
  (case3 (Val get_r @@ (Val dqP @@ Ref "r"))
     (case3 (Val dqP @@ Ref "m")
        (Val instOKBP @@ fk (Val dqP @@ Ref "t") (fk (Val get_r @@ (Val dqP @@ Ref "r")) (Val dqP @@ Ref "m"))
           @@ sm (BigStep.updates.lab (fk (Val pB_nm) (Val qP @@ (Val newS_prog @@ (Val 'I @@ Ref "r") @@ (Val 'I @@ Ref "t") @@ (Val 'I @@ Ref "m"))))) @@ Val Lf)
        "u1" (Val instOKBP @@ fk (Val dqP @@ Ref "t") (fk (Val get_r @@ (Val dqP @@ Ref "r")) (Val dqP @@ Ref "m"))
           @@ sm (BigStep.updates.lab (fk (Val pB_nm) (Val qP @@ (Val newS_prog @@ (Val 'I @@ Ref "r") @@ (Val 'I @@ Ref "t") @@ (Val 'I @@ Ref "m"))))) @@ Val Lf)
        "x1" "y1" (Val Lf))
     "u0"
     (case3 (Val dqP @@ Ref "m")
        (Val instOKBP @@ fk (Val dqP @@ Ref "t") (fk (Val get_r @@ (Val dqP @@ Ref "r")) (Val dqP @@ Ref "m"))
           @@ sm (BigStep.updates.lab (fk (Val pB_nm) (Val qP @@ (Val newS_prog @@ (Val 'I @@ Ref "r") @@ (Val 'I @@ Ref "t") @@ (Val 'I @@ Ref "m"))))) @@ Val Lf)
        "u1" (Val instOKBP @@ fk (Val dqP @@ Ref "t") (fk (Val get_r @@ (Val dqP @@ Ref "r")) (Val dqP @@ Ref "m"))
           @@ sm (BigStep.updates.lab (fk (Val pB_nm) (Val qP @@ (Val newS_prog @@ (Val 'I @@ Ref "r") @@ (Val 'I @@ Ref "t") @@ (Val 'I @@ Ref "m"))))) @@ Val Lf)
        "x1" "y1" (Val Lf))
     "x0" "y0" (Val Lf))))).

Lemma condPB_ok : forall r t m, condPB @ r @r t @r m ==> condEB r t m.
Proof.
  intros r t m. unfold condEB.
  pose proof (dqP_ok r) as D1. pose proof (dqP_ok t) as D2. pose proof (dqP_ok m) as D3.
  pose proof (get_r_spec (dqT r)) as G. pose proof (newS_ok r t m) as NS. pose proof (qP_ok (newS r t m)) as Q.
  pose proof (instOKBP_ok (dqT t) (R (dqT r)) (dqT m)) as I.
  destruct (appl_inv _ _ _ _ NS) as [n2 [NS1 NS2]]. destruct (appl_inv _ _ _ _ NS1) as [n1 [NS3 NS4]].
  set (N := R (dqT r)) in *. set (M := dqT m) in *.
  destruct N as [|u|a b]; destruct M as [|v|c d]; cbn [nofk andb];
  try (unfold condPB; evaluate2; repeat first [eassumption | progress evaluate2]; fail);
  destruct (instOKB (dqT t) _ _); cbn [bT] in I;
  unfold condPB; evaluate2; repeat first [exact NS3 | exact NS4 | exact NS2 | exact Q | eassumption | progress evaluate2].
Qed.
Local Opaque condPB.

Definition inst_elimB : Combination := Eval cbv -[equal condPB qP dqP pu1P pu2P r3P pB_nm] in to_tree
  (star "n" (star "a" (star "U"
    (star "r" (star "t" (star "m"
      (Val equal @@ (BigStep.updates.lab (fk (Val pB_nm) (Ref "r"))
                       ''* ((Val qP @@ (Val dqP @@ Ref "t")) ''* (Val qP @@ (Val dqP @@ Ref "m"))))
         @@ Ref "U"
         @@ (Val condPB @@ (Val 'I @@ Ref "r") @@ (Val 'I @@ Ref "t") @@ (Val 'I @@ Ref "m"))
         @@ Val Lf)))
     @@ (Val r3P @@ (Val pu1P @@ Ref "U"))
     @@ (Val pu1P @@ (Val pu2P @@ Ref "U"))
     @@ (Val pu2P @@ (Val pu2P @@ Ref "U")))))).

Definition instEB (U : Combination) : Combination :=
  let r := R3c (PU1 U) in let t := PU1 (PU2 U) in let m := PU2 (PU2 U) in
  if combination_eq_dec ('label[Fk pB_nm r] '* (qT (dqT t) '* qT (dqT m))) U then condEB r t m else Lf.

Lemma inst_elimB_ok : forall n a U, inst_elimB @ n @r a @r U ==> instEB U.
Proof.
  intros n a U. unfold instEB.
  pose proof (pu1P_ok U) as P1. pose proof (pu2P_ok U) as P2.
  pose proof (pu1P_ok (PU2 U)) as P3. pose proof (pu2P_ok (PU2 U)) as P4.
  pose proof (r3P_ok (PU1 U)) as P5.
  set (r := R3c (PU1 U)) in *. set (t := PU1 (PU2 U)) in *. set (m := PU2 (PU2 U)) in *.
  pose proof (condPB_ok r t m) as C.
  destruct (appl_inv _ _ _ _ C) as [c2 [C1 C2]]. destruct (appl_inv _ _ _ _ C1) as [c1 [C3 C4]].
  pose proof (dqP_ok t) as D1. pose proof (dqP_ok m) as D2.
  pose proof (qP_ok (dqT t)) as Q1. pose proof (qP_ok (dqT m)) as Q2.
  pose proof (equal_bt ('label[Fk pB_nm r] '* (qT (dqT t) '* qT (dqT m))) U) as E.
  destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  destruct (combination_eq_dec _ _); cbn [bt] in E2;
  unfold inst_elimB; evaluate2; repeat first [exact C3 | exact C4 | exact C2 | eassumption | progress evaluate2].
Qed.
Local Opaque inst_elimB.

Definition instcB : Combination := Eval cbv -[newS_prog qP get_r pB_nm] in to_tree (star "v"
  (star "p" (star "w"
     (BigStep.updates.tagger_t (fk (Val pB_nm) (Val qP @@ (Val newS_prog @@ R4 (Ref "p") @@ (Val 'fst @@ Ref "w") @@ (Val 'snd @@ Ref "w"))))
        @@ fk (Val Lf) (fk (fk (Val (tg 8)) (fk (fk (Ref "p" @@ Val Lf) (fk (fk (Val 'fst @@ Ref "w") (Val 'snd @@ Ref "w")) (Val Lf))) (Val Lf))) (Val Lf))))
   @@ (Val 'fst @@ Ref "v") @@ (Val 'snd @@ Ref "v"))).

Lemma instcB_eval : forall x r t m,
  instcB @ ('tagged['K1 x, Fk pB_nm r] '* (t '* m)) ==> 'tagged['K1 (Xin x t m), Fk pB_nm (qT (newS r t m))].
Proof.
  intros x r t m.
  pose proof (fst_pair ('tagged['K1 x, Fk pB_nm r]) (t '* m)) as F1.
  pose proof (snd_pair ('tagged['K1 x, Fk pB_nm r]) (t '* m)) as F2.
  pose proof (fst_pair t m) as F3. pose proof (snd_pair t m) as F4.
  pose proof (get_r_spec ('tagged['K1 x, Fk pB_nm r])) as G1; cbn [R] in G1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk pB_nm r)])) as G2; cbn [R] in G2.
  pose proof (get_r_spec ('K1 (Fk pB_nm r))) as G3; cbn [R] in G3.
  pose proof (get_r_spec (Fk pB_nm r)) as G4; cbn [R] in G4.
  pose proof (newS_ok r t m) as NS. pose proof (qP_ok (newS r t m)) as Q.
  destruct (appl_inv _ _ _ _ NS) as [n2 [NS1 NS2]]. destruct (appl_inv _ _ _ _ NS1) as [n1 [NS3 NS4]].
  unfold instcB, Xin. evaluate2; repeat first [exact NS3 | exact NS4 | exact NS2 | exact Q | eassumption | progress evaluate2].
Qed.

Definition instB_nm : Combination := Nat.iter 94 Sm Lf.
Definition D_instB : Combination := guard1 instcB '* inst_elimB.
Definition instB_prf : Combination := 'tagged[instcB, instB_nm].

Lemma instcB_concrete : concreteb instcB = true.
Proof. vm_compute. reflexivity. Qed.

(** Rule 8 of chkB. *)
Lemma chk_instB : forall C1 A B N T M, chkB C1 = Some (Fk (Fk A B) N) -> nofk N = true -> nofk M = true ->
  instOKB T N M = true -> chkB (Fk (tg 8) (Fk C1 (Fk T M))) = Some (Fk (Fk (cpT A T) (cpT B T)) M).
Proof.
  intros C1 A B N T M H1 HN HM HI.
  replace (tg 8) with (Sm (Sm (Sm (Sm (Sm (Sm (Sm (Sm Lf)))))))) by reflexivity.
  cbn [chkB]. rewrite H1.
  destruct N as [|u|a b]; [| |discriminate]; (destruct M as [|v|c d]; [| |discriminate]); rewrite HI; reflexivity.
Qed.

(** ** Soundness of ind and inst, at any ontology that declares the family *)
Section PB2.
Variable O : Combination.
Hypothesis HO : forall r D, O @ Fk pB_nm r @r tp O ==> Sm D -> D = D_prfB r.
Hypothesis HA : forall r, O @ Fk pB_nm r @r tp O ==> Sm (D_prfB r).
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Theorem indB_decl_sound : decl_sound O indB_nm D_indB.
Proof using HO HA.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec indcB C)) as E.
  destruct (combination_eq_dec indcB C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact indcB_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (ind_elimB_ok _ _ U)) as EU.
  unfold indEB in EU. set (r1 := R3c (PU1 U)) in *. set (r2 := R3c (PU2 U)) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (indSB r1 r2) as [m|] eqn:Et; [|discriminate]. injection EU as ->.
  rewrite HU in Hv. destruct (pair_type_inv O v _ _ Hv) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (proofB_inv O HO v1 r1 Hv1) as [x1 [X1 [A [B [N [-> [Hx1 [Ec1 Er1]]]]]]]].
  destruct (proofB_inv O HO v2 r2 Hv2) as [x2 [X2 [B2 [D [N2 [-> [Hx2 [Ec2 Er2]]]]]]]].
  destruct (indSB_spec _ _ _ Et) as [f [G [H [ps [Lx [Eb [Es [Hi ->]]]]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (indcB_eval x1 r1 x2 r2 _ _ Et)) as ->.
  cbn [L].
  rewrite <- Er1, Eb in Ec1. rewrite <- Er2, Es in Ec2.
  destruct (accepted_forkB X1 _ Ec1) as [a1 [b1 [c1 ->]]].
  destruct (fork_value O x1 a1 b1 c1 Hx1) as [y1 [z1 [-> _]]].
  set (S' := Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (Sm (Fk (Sm Lf) Lx))).
  set (Q := qT (Fk f (Fk G (Fk H ps)))).
  set (X' := Xind (Fk (Fk a1 b1) c1) X2 Q).
  assert (Hg2 : pgFB (qT S') ('K1 X') = 'K).
  { cbn [pgFB]. unfold X', Xind, Q.
    replace (dqT (Fk (Fk (tg 10) (Fk (Fk (Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf) (qT (Fk f (Fk G (Fk H ps))))) Lf)) Lf))
      with (Fk (tg 10) (Fk (Fk (dqT (Fk (Fk a1 b1) c1)) (dqT X2)) (Fk f (Fk G (Fk H ps)))))
      by (cbn [dqT tg Nat.iter]; rewrite dqT_qT; reflexivity).
    rewrite (chk_indB _ _ _ _ _ _ _ Ec1 Ec2 Hi). cbn [optS]. rewrite dqT_qT. fold S'.
    destruct (combination_eq_dec _ _) as [|n]; [reflexivity|contradiction]. }
  apply (infer_tag O _ _ ('K1 X') (D_prfB (qT S'))); [ |apply HA|].
  - unfold Xind, X'.
    assert (HQ : Q : Q) by (apply concrete_is_self_typed, qT_concrete).
    apply infer_fork with (U1 := Lf) (U2 := Xind (Fk (Fk a1 b1) c1) X2 Q); [reflexivity|apply infer_leaf| |reflexivity].
    unfold Xind.
    apply infer_fork with (U1 := Fk (tg 10) (Fk (Fk (Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf) Q) Lf)) (U2 := Lf); [reflexivity| |apply infer_leaf|reflexivity].
    apply infer_fork with (U1 := tg 10) (U2 := Fk (Fk (Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf) Q) Lf); [reflexivity| | |reflexivity].
    + apply concrete_is_self_typed; reflexivity.
    + apply infer_fork with (U1 := Fk (Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf) Q) (U2 := Lf); [reflexivity| |apply infer_leaf|reflexivity].
      apply infer_fork with (U1 := Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf) (U2 := Q); [reflexivity| |exact HQ|reflexivity].
      apply infer_fork with (U1 := Fk (Fk (Fk a1 b1) c1) X2) (U2 := Lf); [reflexivity| |apply infer_leaf|reflexivity].
      apply infer_fork with (U1 := Fk (Fk a1 b1) c1) (U2 := X2); [reflexivity|exact Hx1|exact Hx2|reflexivity].
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prfB_guard_ok (qT S') ('K1 X')) as G'. rewrite Hg2 in G'. exact G'.
Qed.

Theorem instB_decl_sound : decl_sound O instB_nm D_instB.
Proof using HO HA.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec instcB C)) as E.
  destruct (combination_eq_dec instcB C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact instcB_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (inst_elimB_ok _ _ U)) as EU.
  unfold instEB in EU. set (r := R3c (PU1 U)) in *. set (t := PU1 (PU2 U)) in *. set (m := PU2 (PU2 U)) in *.
  destruct (combination_eq_dec _ U) as [HU|]; [|discriminate].
  unfold condEB in EU. set (ns := newS r t m) in EU.
  destruct (nofk (R (dqT r))) eqn:HN; [|discriminate].
  destruct (nofk (dqT m)) eqn:HM; [|discriminate].
  destruct (instOKB (dqT t) (R (dqT r)) (dqT m)) eqn:HI; [|discriminate].
  cbn [andb] in EU. assert (EV : V = 'label[Fk pB_nm (qT ns)]) by congruence. subst V. clear EU.
  rewrite <- HU in Hv. destruct (pair_type_inv O v _ _ Hv) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (pair_type_inv O v2 _ _ Hv2) as [w1 [w2 [-> [Hw1 Hw2]]]].
  apply quoted_values_forced in Hw1. apply quoted_values_forced in Hw2. subst w1 w2.
  destruct (proofB_inv O HO v1 r Hv1) as [x [X [A [B [N [-> [Hx [Ec Er]]]]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (instcB_eval x r (qT (dqT t)) (qT (dqT m)))) as ->.
  set (T := dqT t) in *. set (M := dqT m) in *.
  rewrite Er in HN, HI. cbn [R] in HN, HI.
  assert (ES1 : ns = Fk (Fk (cpT A T) (cpT B T)) M) by (unfold ns, newS; fold T M; rewrite Er; reflexivity).
  assert (ES2 : newS r (qT T) (qT M) = Fk (Fk (cpT A T) (cpT B T)) M)
    by (unfold newS; rewrite !dqT_qT, Er; reflexivity).
  rewrite ES1, ES2.
  destruct (accepted_forkB X _ Ec) as [a1 [b1 [c1 ->]]].
  destruct (type_Fk_inv O _ _ _ Hx) as [[n' E']|[y [z [-> [_ [_ [_ _]]]]]]]; [discriminate|].
  set (X' := Xin (Fk (Fk a1 b1) c1) (qT T) (qT M)).
  assert (Hg2 : pgFB (qT (Fk (Fk (cpT A T) (cpT B T)) M)) ('K1 X') = 'K).
  { cbn [pgFB].
    replace (dqT X') with (Fk (tg 8) (Fk (dqT (Fk (Fk a1 b1) c1)) (Fk (dqT (qT T)) (dqT (qT M))))) by reflexivity.
    rewrite !dqT_qT. rewrite (chk_instB _ _ _ _ _ _ Ec HN HM HI). cbn [optS].
    destruct (combination_eq_dec _ _) as [|n]; [reflexivity|contradiction]. }
  pose proof (nofk_qT M HM) as HqM.
  apply (infer_tag O _ _ ('K1 X') (D_prfB (qT (Fk (Fk (cpT A T) (cpT B T)) M))));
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
    pose proof (prfB_guard_ok (qT (Fk (Fk (cpT A T) (cpT B T)) M)) ('K1 X')) as G. rewrite Hg2 in G. exact G.
Qed.
End PB2.

(** ** What the eliminators return at proof types *)
Lemma indEB_at : forall f G H ps Lx, indBTs ps = true ->
  indEB (ProofB (baseL f G ps Lx) '* ProofB (stepL f H ps Lx)) =
  Sm (ProofB (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (Sm (Fk (Sm Lf) Lx)))).
Proof.
  intros f G H ps Lx Hi. unfold indEB, PU1, PU2, R3c, ProofB, pB_name. cbn [L R].
  destruct (combination_eq_dec _ _) as [_|n]; [|contradiction].
  rewrite (indSB_hit f G H ps Lx Hi). reflexivity.
Qed.

Lemma instEB_at : forall A B N T M,
  instEB (ProofB (Fk (Fk A B) N) '* (qT T '* qT M)) =
  if nofk N && nofk M && instOKB T N M then Sm (ProofB (Fk (Fk (cpT A T) (cpT B T)) M)) else Lf.
Proof.
  intros A B N T M. unfold instEB, PU1, PU2, R3c, ProofB, pB_name. cbn [L R]. rewrite !dqT_qT.
  destruct (combination_eq_dec _ _) as [_|n]; [|contradiction].
  unfold condEB, newS. rewrite !dqT_qT. cbn [L R]. reflexivity.
Qed.

Definition r88_results := (indB_decl_sound, instB_decl_sound, indEB_at, instEB_at, chk_indB, chk_instB).
