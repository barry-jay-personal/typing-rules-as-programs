(** * r122 (2026-12-05): the rule generators rule0/1/2, flat (DESIGN_FLAT stage 4, on src_type42).
    As r115-r118, with the rule parameter X = Fk t P held as the singleton sg X (r119)
    instead of the quotation qT X:
        rule0F : Sg (Fk t P)                          -> Pf J
        rule1F : Sg (Fk t P) '* Pf J1                 -> Pf J
        rule2F : Sg (Fk t P) '* (Pf J1 '* Pf J2)      -> Pf J
    - the carrier body reads X raw from the argument by sg_read; it reads the
      certificates raw from the argument carriers and fills the holes by sub (r121);
    - the eliminator reads X raw from the argument type Sg X (no qP (dqP x) = x check),
      and J_i raw from Pf J_i;
    - the carrier is comp gRFk (pr (K1 (sg tm)) I), pinned by sg_unique (r121's carrier_pinned).
    The extraction lists E0/E1/E2 and the rule node, templates tm_r0..tm_r2 and checker
    lemmas are r115/r116's, unchanged.  The local ontology O_R (Pf, Sg, the three rows)
    states the examples; the full ontology is stage 5. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require r85 r89 r91 r99 r100 r102 r113 r118.
From Reflect Require Import r1 r92 r97 r98 r101 r103 r104 r108 r109 r110 r111 r115 r116 r119 r120 r121.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation St := BigStep.updates.stem_of.
Local Notation get_s := BigStep.updates.get_s.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.

Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged.

(** ** The carrier bodies: argument sg tm '* (sg X '* ...) *)
Definition gRF0 : Combination := Eval cbv -[extQ4_1 chkHF subF sg_read get_r get_l get_s pf_nm sg_nm sgtab] in
  to_tree (star "a"
   ((star "tm" (star "x"
      ((star "c"
          (BigStep.updates.tagger_t (fk (Val pf_nm)
             (Val chkHF @@ fk (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "c")) (fk (Val Lf) (Ref "c"))))
            @@ (BigStep.updates.tagger_t (fk (Val sg_nm) (Val subF @@ fk (Val Lf) (Ref "c"))) @@ Val 'K)))
        @@ (Val extQ4_1 @@ fk (Ref "tm") (fk (Ref "x") (Val Lf))))))
    @@ (Val sg_read @@ (Val 'fst @@ Ref "a")) @@ (Val sg_read @@ (Val 'snd @@ Ref "a")))).

Definition gRF1 : Combination := Eval cbv -[extQ4_1 chkHF subF sg_read get_r get_l get_s pf_nm sg_nm sgtab] in
  to_tree (star "a"
   ((star "tm" (star "x" (star "v"
      ((star "H"
         ((star "c"
            (BigStep.updates.tagger_t (fk (Val pf_nm)
               (Val chkHF @@ fk (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "c")) (fk (Ref "H") (Ref "c"))))
              @@ (BigStep.updates.tagger_t (fk (Val sg_nm)
                    (Val subF @@ fk (fk (CVt (Ref "v")) (Val Lf)) (Ref "c"))) @@ Val 'K)))
          @@ (Val extQ4_1 @@ fk (Ref "tm") (fk (Ref "x") (Ref "H")))))
       @@ fk (R4t (Ref "v")) (Val Lf)))))
    @@ (Val sg_read @@ (Val 'fst @@ Ref "a")) @@ (Val sg_read @@ (Val 'fst @@ (Val 'snd @@ Ref "a")))
    @@ (Val 'snd @@ (Val 'snd @@ Ref "a")))).

Definition gRF2 : Combination := Eval cbv -[extQ4_1 chkHF subF sg_read get_r get_l get_s pf_nm sg_nm sgtab] in
  to_tree (star "a"
   ((star "tm" (star "x" (star "p" (star "q"
      ((star "H"
         ((star "c"
            (BigStep.updates.tagger_t (fk (Val pf_nm)
               (Val chkHF @@ fk (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "c")) (fk (Ref "H") (Ref "c"))))
              @@ (BigStep.updates.tagger_t (fk (Val sg_nm)
                    (Val subF @@ fk (fk (CVt (Ref "p")) (fk (CVt (Ref "q")) (Val Lf))) (Ref "c"))) @@ Val 'K)))
          @@ (Val extQ4_1 @@ fk (Ref "tm") (fk (Ref "x") (Ref "H")))))
       @@ fk (R4t (Ref "p")) (fk (R4t (Ref "q")) (Val Lf)))))))
    @@ (Val sg_read @@ (Val 'fst @@ Ref "a")) @@ (Val sg_read @@ (Val 'fst @@ (Val 'snd @@ Ref "a")))
    @@ (Val 'fst @@ (Val 'snd @@ (Val 'snd @@ Ref "a"))) @@ (Val 'snd @@ (Val 'snd @@ (Val 'snd @@ Ref "a"))))).

Lemma gRF0_eval : forall tm X,
  gRF0 @ (sg tm '* sg X)
    ==> 'tagged[sg (sub Lf (extT4 tm (E0 X))), Fk pf_nm (chkH Lf (extT4 tm (E0 X)))].
Proof.
  intros tm X. set (c := extT4 tm (E0 X)).
  pose proof (fst_pair (sg tm) (sg X)) as F1. pose proof (snd_pair (sg tm) (sg X)) as F2.
  pose proof (sg_read_ok tm) as D0. pose proof (sg_read_ok X) as DX.
  pose proof (extQ4_1_ok tm (E0 X)) as E. fold c in E.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 Lf c) as K. change (chkHt tableT4 Lf c) with (chkH Lf c) in K.
  pose proof (subF_ok Lf c) as S.
  unfold gRF0, E0, sg in *. run.
Qed.

Lemma gRF1_eval : forall tm X c1 J1,
  gRF1 @ (sg tm '* (sg X '* 'tagged[sg c1, Fk pf_nm J1]))
    ==> 'tagged[sg (sub (Fk c1 Lf) (extT4 tm (E1 X J1))), Fk pf_nm (chkH (L1 J1) (extT4 tm (E1 X J1)))].
Proof.
  intros tm X c1 J1. set (H := L1 J1). set (c := extT4 tm (E1 X J1)).
  set (v := sg X '* 'tagged[sg c1, Fk pf_nm J1]).
  pose proof (fst_pair (sg tm) v) as F1. pose proof (snd_pair (sg tm) v) as F2.
  pose proof (fst_pair (sg X) ('tagged[sg c1, Fk pf_nm J1])) as F3.
  pose proof (snd_pair (sg X) ('tagged[sg c1, Fk pf_nm J1])) as F4.
  unfold v in *.
  pose proof (sg_read_ok tm) as D0. pose proof (sg_read_ok X) as DX.
  destruct (tagged_R4F (sg c1) pf_nm J1) as (a & b & c' & G1 & G2 & G3 & G4).
  destruct (tagged_CV c1 (Fk pf_nm J1)) as (a1 & b1 & d1 & V1 & V2 & V3 & V4).
  pose proof (extQ4_1_ok tm (E1 X J1)) as E. fold c in E.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 H c) as K. change (chkHt tableT4 H c) with (chkH H c) in K.
  pose proof (subF_ok (Fk c1 Lf) c) as S.
  unfold gRF1, H, E1, L1, sg in *. run.
Qed.

Lemma gRF2_eval : forall tm X c1 J1 c2 J2,
  gRF2 @ (sg tm '* (sg X '* ('tagged[sg c1, Fk pf_nm J1] '* 'tagged[sg c2, Fk pf_nm J2])))
    ==> 'tagged[sg (sub (Fk c1 (Fk c2 Lf)) (extT4 tm (E2 X J1 J2))),
                Fk pf_nm (chkH (L2 J1 J2) (extT4 tm (E2 X J1 J2)))].
Proof.
  intros tm X c1 J1 c2 J2. set (H := L2 J1 J2). set (c := extT4 tm (E2 X J1 J2)).
  set (w := 'tagged[sg c1, Fk pf_nm J1] '* 'tagged[sg c2, Fk pf_nm J2]).
  set (v := sg X '* w).
  pose proof (fst_pair (sg tm) v) as F1. pose proof (snd_pair (sg tm) v) as F2.
  pose proof (fst_pair (sg X) w) as F3. pose proof (snd_pair (sg X) w) as F4.
  pose proof (fst_pair ('tagged[sg c1, Fk pf_nm J1]) ('tagged[sg c2, Fk pf_nm J2])) as F5.
  pose proof (snd_pair ('tagged[sg c1, Fk pf_nm J1]) ('tagged[sg c2, Fk pf_nm J2])) as F6.
  unfold v, w in *.
  pose proof (sg_read_ok tm) as D0. pose proof (sg_read_ok X) as DX.
  destruct (tagged_R4F (sg c1) pf_nm J1) as (a & b & c' & G1 & G2 & G3 & G4).
  destruct (tagged_R4F (sg c2) pf_nm J2) as (a' & b' & c1' & H1 & H2 & H3 & H4).
  destruct (tagged_CV c1 (Fk pf_nm J1)) as (e1 & f1 & d1 & V1 & V2 & V3 & V4).
  destruct (tagged_CV c2 (Fk pf_nm J2)) as (e2 & f2 & d2 & W1 & W2 & W3 & W4).
  pose proof (extQ4_1_ok tm (E2 X J1 J2)) as E. fold c in E.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 H c) as K. change (chkHt tableT4 H c) with (chkH H c) in K.
  pose proof (subF_ok (Fk c1 (Fk c2 Lf)) c) as S.
  unfold gRF2, H, E2, L2, sg in *. run.
Qed.

(** The carrier of a template, and its type *)
Definition CRF0 (tm : Combination) : Combination := comp gRF0 (pr ('K1 (sg tm)) 'I).
Definition CRF1 (tm : Combination) : Combination := comp gRF1 (pr ('K1 (sg tm)) 'I).
Definition CRF2 (tm : Combination) : Combination := comp gRF2 (pr ('K1 (sg tm)) 'I).

Lemma gRF0_ok : sg_ok gRF0 = true. Proof. vm_compute. reflexivity. Qed.
Lemma gRF1_ok : sg_ok gRF1 = true. Proof. vm_compute. reflexivity. Qed.
Lemma gRF2_ok : sg_ok gRF2 = true. Proof. vm_compute. reflexivity. Qed.
Lemma CRF0_ok : forall tm, sg_ok (CRF0 tm) = true.
Proof. intros tm. unfold CRF0. rewrite (proj1 (sg_ok_comp_pr _ _)). exact gRF0_ok. Qed.
Lemma CRF1_ok : forall tm, sg_ok (CRF1 tm) = true.
Proof. intros tm. unfold CRF1. rewrite (proj1 (sg_ok_comp_pr _ _)). exact gRF1_ok. Qed.
Lemma CRF2_ok : forall tm, sg_ok (CRF2 tm) = true.
Proof. intros tm. unfold CRF2. rewrite (proj1 (sg_ok_comp_pr _ _)). exact gRF2_ok. Qed.

(** ** The eliminators: X read raw from Sg X, J_i raw from Pf J_i *)
Definition geRF0 (tm : Combination) : Combination :=
  Eval cbv -[equal extQ4_1 chkHF get_r get_l get_s sg_nm pf_nm tableT4] in
  to_tree (star "n" (star "a" (star "U"
   ((star "x"
     ((star "R"
       (Val equal @@ Ref "U" @@ BigStep.updates.lab (fk (Val sg_nm) (Ref "x"))
         @@ (case3 (Ref "R") (Val Lf) "u" (Val Lf) "xa" "ya"
               (sm (BigStep.updates.lab (fk (Val pf_nm) (Ref "R")))))
         @@ Val Lf))
      @@ (Val chkHF @@ fk (Val tableT4) (fk (Val Lf) (Val extQ4_1 @@ fk (Val tm) (fk (Ref "x") (Val Lf)))))))
    @@ R3 (Ref "U"))))).

Definition gERF0 (tm U : Combination) : Combination :=
  let X := R3c U in let R := chkH Lf (extT4 tm (E0 X)) in
  if combination_eq_dec U (Sg X) then
    match R with Fk _ _ => Sm (Pf R) | _ => Lf end
  else Lf.

Lemma geRF0_ok : forall tm m a U, geRF0 tm @ m @r a @r U ==> gERF0 tm U.
Proof.
  intros tm m a U. unfold gERF0, R3c, Sg, Pf.
  pose proof (get_r_spec U) as G1. pose proof (get_r_spec (Ro U)) as G2. pose proof (get_r_spec (Ro (Ro U))) as G3.
  set (x := Ro (Ro (Ro U))) in *.
  pose proof (extQ4_1_ok tm (E0 x)) as E.
  pose proof (chkHF_ok tableT4 Lf (extT4 tm (E0 x))) as K.
  change (chkHt tableT4 Lf (extT4 tm (E0 x))) with (chkH Lf (extT4 tm (E0 x))) in K.
  pose proof (equal_bt U ('label[Fk sg_nm x])) as E1. sp2 E1.
  destruct (chkH Lf (extT4 tm (E0 x))) as [|u0|xa ya] eqn:ER.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geRF0, E0 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geRF0, E0 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geRF0, E0 in *; run.
Qed.

Definition geRF1 (tm : Combination) : Combination :=
  Eval cbv -[equal extQ4_1 chkHF get_r get_l get_s sg_nm pf_nm tableT4] in
  to_tree (star "n" (star "a" (star "U"
   ((star "x" (star "r"
      ((star "H"
         ((star "R"
            (Val equal @@ Ref "U"
               @@ (BigStep.updates.lab (fk (Val sg_nm) (Ref "x")) ''* BigStep.updates.lab (fk (Val pf_nm) (Ref "r")))
              @@ (case3 (Ref "R") (Val Lf) "u" (Val Lf) "xa" "ya"
                    (sm (BigStep.updates.lab (fk (Val pf_nm) (Ref "R")))))
              @@ Val Lf))
          @@ (Val chkHF @@ fk (Val tableT4) (fk (Ref "H")
                (Val extQ4_1 @@ fk (Val tm) (fk (Ref "x") (Ref "H")))))))
       @@ fk (Ref "r") (Val Lf))))
    @@ XU1 @@ XU2)))).

Definition gERF1 (tm U : Combination) : Combination :=
  let X := R3c (PU1 U) in let J1 := R3c (PU2 U) in
  let R := chkH (L1 J1) (extT4 tm (E1 X J1)) in
  if combination_eq_dec U (Sg X '* Pf J1) then
    match R with Fk _ _ => Sm (Pf R) | _ => Lf end
  else Lf.

Lemma geRF1_ok : forall tm m a U, geRF1 tm @ m @r a @r U ==> gERF1 tm U.
Proof.
  intros tm m a U. unfold gERF1, PU1, PU2, R3c, Sg, Pf.
  set (P0 := match Lo U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (Lo U)) as A2.
  assert (A2b : get_s @ Lo U ==> P0) by (unfold P0; destruct (Lo U); exact A2). clear A2.
  pose proof (get_r_spec P0) as A3. pose proof (get_r_spec (Ro P0)) as A4.
  pose proof (get_r_spec (Ro (Ro P0))) as A5. pose proof (get_r_spec (Ro (Ro (Ro P0)))) as A6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro P0))))) as A7.
  pose proof (get_r_spec U) as B3. pose proof (get_r_spec (Ro U)) as B4.
  pose proof (get_r_spec (Ro (Ro U))) as B5. pose proof (get_r_spec (Ro (Ro (Ro U)))) as B6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro U))))) as B7.
  set (x := Ro (Ro (Ro (Ro (Ro P0))))) in *. set (r := Ro (Ro (Ro (Ro (Ro U))))) in *.
  set (H := L1 r).
  pose proof (extQ4_1_ok tm (E1 x r)) as E.
  pose proof (chkHF_ok tableT4 H (extT4 tm (E1 x r))) as K.
  change (chkHt tableT4 H (extT4 tm (E1 x r))) with (chkH H (extT4 tm (E1 x r))) in K.
  pose proof (equal_bt U ('label[Fk sg_nm x] '* 'label[Fk pf_nm r])) as E1'. sp2 E1'.
  destruct (chkH H (extT4 tm (E1 x r))) as [|u0|xa ya] eqn:ER.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geRF1, H, E1, L1 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geRF1, H, E1, L1 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geRF1, H, E1, L1 in *; run.
Qed.

Definition geRF2 (tm : Combination) : Combination :=
  Eval cbv -[equal extQ4_1 chkHF get_r get_l get_s sg_nm pf_nm tableT4] in
  to_tree (star "n" (star "a" (star "U"
   ((star "x" (star "r1" (star "r2"
      ((star "H"
         ((star "R"
            (Val equal @@ Ref "U"
               @@ (BigStep.updates.lab (fk (Val sg_nm) (Ref "x"))
                    ''* (BigStep.updates.lab (fk (Val pf_nm) (Ref "r1")) ''* BigStep.updates.lab (fk (Val pf_nm) (Ref "r2"))))
              @@ (case3 (Ref "R") (Val Lf) "u" (Val Lf) "xa" "ya"
                    (sm (BigStep.updates.lab (fk (Val pf_nm) (Ref "R")))))
              @@ Val Lf))
          @@ (Val chkHF @@ fk (Val tableT4) (fk (Ref "H")
                (Val extQ4_1 @@ fk (Val tm) (fk (Ref "x") (Ref "H")))))))
       @@ fk (Ref "r1") (fk (Ref "r2") (Val Lf))))))
    @@ XU1 @@ R3 (r85.P1t (r85.P2t (Ref "U"))) @@ R3 (r85.P2t (r85.P2t (Ref "U"))))))).

Definition gERF2 (tm U : Combination) : Combination :=
  let X := R3c (PU1 U) in let J1 := R3c (PU1 (PU2 U)) in let J2 := R3c (PU2 (PU2 U)) in
  let R := chkH (L2 J1 J2) (extT4 tm (E2 X J1 J2)) in
  if combination_eq_dec U (Sg X '* (Pf J1 '* Pf J2)) then
    match R with Fk _ _ => Sm (Pf R) | _ => Lf end
  else Lf.

Lemma geRF2_ok : forall tm m a U, geRF2 tm @ m @r a @r U ==> gERF2 tm U.
Proof.
  intros tm m a U. unfold gERF2, PU1, PU2, R3c, Sg, Pf.
  set (P0 := match Lo U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (Lo U)) as A2.
  assert (A2b : get_s @ Lo U ==> P0) by (unfold P0; destruct (Lo U); exact A2). clear A2.
  pose proof (get_r_spec P0) as A3. pose proof (get_r_spec (Ro P0)) as A4.
  pose proof (get_r_spec (Ro (Ro P0))) as A5. pose proof (get_r_spec (Ro (Ro (Ro P0)))) as A6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro P0))))) as A7.
  pose proof (get_r_spec U) as B1. pose proof (get_r_spec (Ro U)) as B2.
  set (W := Ro (Ro U)) in *.
  set (Q0 := match Lo W with Sm P => P | _ => Lf end).
  pose proof (get_l_spec W) as C1. pose proof (get_s_spec (Lo W)) as C2.
  assert (C2b : get_s @ Lo W ==> Q0) by (unfold Q0; destruct (Lo W); exact C2). clear C2.
  pose proof (get_r_spec Q0) as C3. pose proof (get_r_spec (Ro Q0)) as C4.
  pose proof (get_r_spec (Ro (Ro Q0))) as C5. pose proof (get_r_spec (Ro (Ro (Ro Q0)))) as C6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro Q0))))) as C7.
  pose proof (get_r_spec W) as D1. pose proof (get_r_spec (Ro W)) as D2.
  pose proof (get_r_spec (Ro (Ro W))) as D3. pose proof (get_r_spec (Ro (Ro (Ro W)))) as D4.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro W))))) as D5.
  set (x := Ro (Ro (Ro (Ro (Ro P0))))) in *. set (r1 := Ro (Ro (Ro (Ro (Ro Q0))))) in *.
  set (r2 := Ro (Ro (Ro (Ro (Ro W))))) in *.
  set (H := L2 r1 r2).
  pose proof (extQ4_1_ok tm (E2 x r1 r2)) as E.
  pose proof (chkHF_ok tableT4 H (extT4 tm (E2 x r1 r2))) as K.
  change (chkHt tableT4 H (extT4 tm (E2 x r1 r2))) with (chkH H (extT4 tm (E2 x r1 r2))) in K.
  pose proof (equal_bt U ('label[Fk sg_nm x] '* ('label[Fk pf_nm r1] '* 'label[Fk pf_nm r2]))) as E1'. sp2 E1'.
  destruct (chkH H (extT4 tm (E2 x r1 r2))) as [|u0|xa ya] eqn:ER.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geRF2, H, E2, L2, r85.P1t, r85.P2t in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geRF2, H, E2, L2, r85.P1t, r85.P2t in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geRF2, H, E2, L2, r85.P1t, r85.P2t in *; run.
Qed.

Definition D_RF0 (tm : Combination) : Combination := guard1 (sty (CRF0 tm)) '* geRF0 tm.
Definition D_RF1 (tm : Combination) : Combination := guard1 (sty (CRF1 tm)) '* geRF1 tm.
Definition D_RF2 (tm : Combination) : Combination := guard1 (sty (CRF2 tm)) '* geRF2 tm.

(** ** Soundness, once for every template, at any O declaring Pf and Sg *)
Section RFSound.
Variable O : Combination.
Hypothesis HP : declares_Pf O.
Hypothesis HS : declares_Sg O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Theorem gRF0_decl_sound : forall tm nm, decl_sound O nm (D_RF0 tm).
Proof.
  intros tm nm k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC (CRF0_ok tm) Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (geRF0_ok _ _ _ U)) as EU.
  unfold gERF0 in EU. cbv zeta in EU. set (X := R3c U) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (chkH Lf (extT4 tm (E0 X))) as [|u|x0 y0] eqn:ER; [discriminate|discriminate|].
  injection EU as EV. subst V. rewrite HU in Hv. apply (sg_value O HS) in Hv. subst v.
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (CtF_eval _ _ _ _ (gRF0_eval tm X))) as ->.
  rewrite ER.
  apply (tmplF_result O HP HS Lf Lf); [|exact ER|reflexivity].
  intros i. rewrite !nthP_Lf. reflexivity.
Qed.

Theorem gRF1_decl_sound : forall tm nm, decl_sound O nm (D_RF1 tm).
Proof.
  intros tm nm k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC (CRF1_ok tm) Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (geRF1_ok _ _ _ U)) as EU.
  unfold gERF1 in EU. cbv zeta in EU. set (X := R3c (PU1 U)) in *. set (J1 := R3c (PU2 U)) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (chkH (L1 J1) (extT4 tm (E1 X J1))) as [|u|x0 y0] eqn:ER; [discriminate|discriminate|].
  injection EU as EV. subst V. rewrite HU in Hv.
  destruct (pair_type_inv O v _ _ Hv) as [v0 [v1 [-> [Hv0 Hv1]]]].
  apply (sg_value O HS) in Hv0. subst v0.
  destruct (Pf_holds_sg O HP HS v1 J1 Hv1) as [c1 [-> [Hc1 _]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (CtF_eval _ _ _ _ (gRF1_eval tm X c1 J1))) as ->.
  rewrite ER.
  apply (tmplF_result O HP HS (Fk c1 Lf) (L1 J1)); [|exact ER|reflexivity].
  intros i. destruct i as [|j|]; cbn [nthP Lo Ro]; [exact Hc1|rewrite !nthP_Lf; reflexivity|reflexivity].
Qed.

Theorem gRF2_decl_sound : forall tm nm, decl_sound O nm (D_RF2 tm).
Proof.
  intros tm nm k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC (CRF2_ok tm) Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (geRF2_ok _ _ _ U)) as EU.
  unfold gERF2 in EU. cbv zeta in EU. set (X := R3c (PU1 U)) in *.
  set (J1 := R3c (PU1 (PU2 U))) in *. set (J2 := R3c (PU2 (PU2 U))) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (chkH (L2 J1 J2) (extT4 tm (E2 X J1 J2))) as [|u|x0 y0] eqn:ER; [discriminate|discriminate|].
  injection EU as EV. subst V. rewrite HU in Hv.
  destruct (pair_type_inv O v _ _ Hv) as [v0 [v' [-> [Hv0 Hv']]]].
  apply (sg_value O HS) in Hv0. subst v0.
  destruct (pair_type_inv O v' _ _ Hv') as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (Pf_holds_sg O HP HS v1 J1 Hv1) as [c1 [-> [Hc1 _]]].
  destruct (Pf_holds_sg O HP HS v2 J2 Hv2) as [c2 [-> [Hc2 _]]].
  apply evaln_eval in Hw.
  pose proof (eval_deterministic _ _ Hw _ (CtF_eval _ _ _ _ (gRF2_eval tm X c1 J1 c2 J2))) as ->.
  rewrite ER.
  apply (tmplF_result O HP HS (Fk c1 (Fk c2 Lf)) (L2 J1 J2)); [|exact ER|reflexivity].
  intros i. destruct i as [|[|j|]|]; cbn [nthP Lo Ro];
    [exact Hc1|exact Hc2|rewrite !nthP_Lf; reflexivity|reflexivity|reflexivity].
Qed.

(** The generator's own value is typed. *)
Lemma genRF_typed : forall ct E nm, sg_ok ct = true -> O @ nm @r tp O ==> Sm (guard1 (sty ct) '* E) ->
  'tagged[ct, nm] : 'label[nm].
Proof.
  intros ct E nm Hok Hr. apply (infer_tag O _ _ (sty ct) (guard1 (sty ct) '* E)); [apply (sg_typed O HS), Hok|exact Hr|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec (sty ct) (sty ct)) as G.
  destruct (combination_eq_dec _ _); [exact G|contradiction].
Qed.
End RFSound.

(** ** The type is exactly the checker's verdict *)
Definition verdictF (R : Combination) : Combination := match R with Fk a b => Sm (Pf (Fk a b)) | _ => Lf end.

Lemma gERF0_at : forall tm X, gERF0 tm (Sg X) = verdictF (chkH Lf (extT4 tm (E0 X))).
Proof.
  intros tm X. unfold gERF0, R3c, Sg. cbn [Ro].
  destruct (combination_eq_dec _ _) as [_|n0]; [|contradiction n0; reflexivity].
  destruct (chkH _ _); reflexivity.
Qed.
Lemma gERF1_at : forall tm X J1, gERF1 tm (Sg X '* Pf J1) = verdictF (chkH (L1 J1) (extT4 tm (E1 X J1))).
Proof.
  intros tm X J1. unfold gERF1, PU1, PU2, R3c, Sg, Pf. cbn [Lo Ro].
  destruct (combination_eq_dec _ _) as [_|n0]; [|contradiction n0; reflexivity].
  destruct (chkH _ _); reflexivity.
Qed.
Lemma gERF2_at : forall tm X J1 J2,
  gERF2 tm (Sg X '* (Pf J1 '* Pf J2)) = verdictF (chkH (L2 J1 J2) (extT4 tm (E2 X J1 J2))).
Proof.
  intros tm X J1 J2. unfold gERF2, PU1, PU2, R3c, Sg, Pf. cbn [Lo Ro].
  destruct (combination_eq_dec _ _) as [_|n0]; [|contradiction n0; reflexivity].
  destruct (chkH _ _); reflexivity.
Qed.

Section RFTypes.
Variable O : Combination.
Theorem gRF0_type : forall tm nm X, O @ nm @r tp O ==> Sm (D_RF0 tm) ->
  tp O @ 'label[nm] @r Sg X ==> verdictF (chkH Lf (extT4 tm (E0 X))).
Proof.
  intros tm nm X Hrow. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geRF0_ok tm nm (tp O) (Sg X)) as E. rewrite gERF0_at in E. exact E.
Qed.
Theorem gRF1_type : forall tm nm X J1, O @ nm @r tp O ==> Sm (D_RF1 tm) ->
  tp O @ 'label[nm] @r (Sg X '* Pf J1) ==> verdictF (chkH (L1 J1) (extT4 tm (E1 X J1))).
Proof.
  intros tm nm X J1 Hrow. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geRF1_ok tm nm (tp O) (Sg X '* Pf J1)) as E. rewrite gERF1_at in E. exact E.
Qed.
Theorem gRF2_type : forall tm nm X J1 J2, O @ nm @r tp O ==> Sm (D_RF2 tm) ->
  tp O @ 'label[nm] @r (Sg X '* (Pf J1 '* Pf J2)) ==> verdictF (chkH (L2 J1 J2) (extT4 tm (E2 X J1 J2))).
Proof.
  intros tm nm X J1 J2 Hrow. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geRF2_ok tm nm (tp O) (Sg X '* (Pf J1 '* Pf J2))) as E. rewrite gERF2_at in E. exact E.
Qed.
End RFTypes.

(** ** The generators rule0F, rule1F, rule2F: fresh names, rows *)
Definition rule0F_nm : Combination := Nat.iter 127 Sm Lf.
Definition rule1F_nm : Combination := Nat.iter 128 Sm Lf.
Definition rule2F_nm : Combination := Nat.iter 129 Sm Lf.
Definition D_rule0F : Combination := D_RF0 tm_r0.
Definition D_rule1F : Combination := D_RF1 tm_r1.
Definition D_rule2F : Combination := D_RF2 tm_r2.
Definition rule0F_prf : Combination := 'tagged[CRF0 tm_r0, rule0F_nm].
Definition rule1F_prf : Combination := 'tagged[CRF1 tm_r1, rule1F_nm].
Definition rule2F_prf : Combination := 'tagged[CRF2 tm_r2, rule2F_nm].

Theorem rulesF_sound : forall O, declares_Pf O -> declares_Sg O ->
  decl_sound O rule0F_nm D_rule0F /\ decl_sound O rule1F_nm D_rule1F /\ decl_sound O rule2F_nm D_rule2F.
Proof.
  intros O HP HS. split; [|split]; [apply (gRF0_decl_sound O HP HS)|apply (gRF1_decl_sound O HP HS)
    |apply (gRF2_decl_sound O HP HS)].
Qed.

Section RuleTypes.
Variable O : Combination.

Theorem rule0F_exact : O @ rule0F_nm @r tp O ==> Sm D_rule0F -> forall t P,
  tp O @ 'label[rule0F_nm] @r Sg (Fk t P) ==> verdictF (chkH Lf (rnode t P Lf Lf)).
Proof. intros Hr t P. rewrite <- tm_r0_ext. exact (gRF0_type O _ _ _ Hr). Qed.
Theorem rule1F_exact : O @ rule1F_nm @r tp O ==> Sm D_rule1F -> forall t P J1,
  tp O @ 'label[rule1F_nm] @r (Sg (Fk t P) '* Pf J1) ==> verdictF (chkH (L1 J1) (rnode t P (hole 0) Lf)).
Proof. intros Hr t P J1. rewrite <- (tm_r1_ext t P J1). exact (gRF1_type O _ _ _ _ Hr). Qed.
Theorem rule2F_exact : O @ rule2F_nm @r tp O ==> Sm D_rule2F -> forall t P J1 J2,
  tp O @ 'label[rule2F_nm] @r (Sg (Fk t P) '* (Pf J1 '* Pf J2))
    ==> verdictF (chkH (L2 J1 J2) (rnode t P (hole 0) (hole 1))).
Proof. intros Hr t P J1 J2. rewrite <- (tm_r2_ext t P J1 J2). exact (gRF2_type O _ _ _ _ _ Hr). Qed.

Lemma verdictF_fork : forall J, isFk J = true -> verdictF J = Sm (Pf J).
Proof. intros [| |a b] H; [discriminate|discriminate|reflexivity]. Qed.

Theorem rule0F_type : O @ rule0F_nm @r tp O ==> Sm D_rule0F -> forall t P J, ruleV4 t P = RJ Lf Lf J ->
  tp O @ 'label[rule0F_nm] @r Sg (Fk t P) ==> Sm (Pf J).
Proof.
  intros Hr t P J E. pose proof (rule0F_exact Hr t P) as K.
  rewrite (chk_rnode_ok Lf t P Lf Lf Lf Lf J E eq_refl eq_refl), verdictF_fork in K by exact (ruleV4_fork _ _ _ _ _ E).
  exact K.
Qed.
Theorem rule1F_type : O @ rule1F_nm @r tp O ==> Sm D_rule1F -> forall t P p1 J J1, ruleV4 t P = RJ p1 Lf J ->
  premOK p1 J1 = true -> tp O @ 'label[rule1F_nm] @r (Sg (Fk t P) '* Pf J1) ==> Sm (Pf J).
Proof.
  intros Hr t P p1 J J1 E H1. pose proof (rule1F_exact Hr t P J1) as K.
  rewrite (chk_rnode_ok (L1 J1) t P (hole 0) Lf p1 Lf J E H1 eq_refl), verdictF_fork in K
    by exact (ruleV4_fork _ _ _ _ _ E).
  exact K.
Qed.
Theorem rule2F_type : O @ rule2F_nm @r tp O ==> Sm D_rule2F -> forall t P p1 p2 J J1 J2, ruleV4 t P = RJ p1 p2 J ->
  premOK p1 J1 = true -> premOK p2 J2 = true ->
  tp O @ 'label[rule2F_nm] @r (Sg (Fk t P) '* (Pf J1 '* Pf J2)) ==> Sm (Pf J).
Proof.
  intros Hr t P p1 p2 J J1 J2 E H1 H2. pose proof (rule2F_exact Hr t P J1 J2) as K.
  rewrite (chk_rnode_ok (L2 J1 J2) t P (hole 0) (hole 1) p1 p2 J E H1 H2), verdictF_fork in K
    by exact (ruleV4_fork _ _ _ _ _ E).
  exact K.
Qed.

Theorem rule0F_refuses : O @ rule0F_nm @r tp O ==> Sm D_rule0F -> forall t P,
  isFk (chkH Lf (rnode t P Lf Lf)) = false -> tp O @ 'label[rule0F_nm] @r Sg (Fk t P) ==> Lf.
Proof. intros Hr t P Hf. pose proof (rule0F_exact Hr t P) as K. destruct (chkH _ _); [exact K|exact K|discriminate]. Qed.
Theorem rule1F_refuses : O @ rule1F_nm @r tp O ==> Sm D_rule1F -> forall t P J1,
  isFk (chkH (L1 J1) (rnode t P (hole 0) Lf)) = false -> tp O @ 'label[rule1F_nm] @r (Sg (Fk t P) '* Pf J1) ==> Lf.
Proof. intros Hr t P J1 Hf. pose proof (rule1F_exact Hr t P J1) as K. destruct (chkH _ _); [exact K|exact K|discriminate]. Qed.
Theorem rule2F_refuses : O @ rule2F_nm @r tp O ==> Sm D_rule2F -> forall t P J1 J2,
  isFk (chkH (L2 J1 J2) (rnode t P (hole 0) (hole 1))) = false ->
  tp O @ 'label[rule2F_nm] @r (Sg (Fk t P) '* (Pf J1 '* Pf J2)) ==> Lf.
Proof.
  intros Hr t P J1 J2 Hf. pose proof (rule2F_exact Hr t P J1 J2) as K. destruct (chkH _ _); [exact K|exact K|discriminate].
Qed.
End RuleTypes.

(** ** Evaluation of the generators *)
Lemma rule0F_eval : forall t P,
  rule0F_prf @ sg (Fk t P) ==> 'tagged[sg (sub Lf (rnode t P Lf Lf)), Fk pf_nm (chkH Lf (rnode t P Lf Lf))].
Proof. intros t P. rewrite <- tm_r0_ext. apply tagged_eval, CtF_eval, gRF0_eval. Qed.
Lemma rule1F_eval : forall t P c1 J1,
  rule1F_prf @ (sg (Fk t P) '* 'tagged[sg c1, Fk pf_nm J1])
    ==> 'tagged[sg (sub (Fk c1 Lf) (rnode t P (hole 0) Lf)), Fk pf_nm (chkH (L1 J1) (rnode t P (hole 0) Lf))].
Proof. intros t P c1 J1. rewrite <- (tm_r1_ext t P J1). apply tagged_eval, CtF_eval, gRF1_eval. Qed.
Lemma rule2F_eval : forall t P c1 J1 c2 J2,
  rule2F_prf @ (sg (Fk t P) '* ('tagged[sg c1, Fk pf_nm J1] '* 'tagged[sg c2, Fk pf_nm J2]))
    ==> 'tagged[sg (sub (Fk c1 (Fk c2 Lf)) (rnode t P (hole 0) (hole 1))),
                Fk pf_nm (chkH (L2 J1 J2) (rnode t P (hole 0) (hole 1)))].
Proof. intros t P c1 J1 c2 J2. rewrite <- (tm_r2_ext t P J1 J2). apply tagged_eval, CtF_eval, gRF2_eval. Qed.

Lemma rule0F_typed : forall O, declares_Sg O -> O @ rule0F_nm @r tp O ==> Sm D_rule0F ->
  infer O @ rule0F_prf ==> Sm ('label[rule0F_nm]).
Proof. intros O HS Hr. exact (genRF_typed O HS _ _ _ (CRF0_ok tm_r0) Hr). Qed.
Lemma rule1F_typed : forall O, declares_Sg O -> O @ rule1F_nm @r tp O ==> Sm D_rule1F ->
  infer O @ rule1F_prf ==> Sm ('label[rule1F_nm]).
Proof. intros O HS Hr. exact (genRF_typed O HS _ _ _ (CRF1_ok tm_r1) Hr). Qed.
Lemma rule2F_typed : forall O, declares_Sg O -> O @ rule2F_nm @r tp O ==> Sm D_rule2F ->
  infer O @ rule2F_prf ==> Sm ('label[rule2F_nm]).
Proof. intros O HS Hr. exact (genRF_typed O HS _ _ _ (CRF2_ok tm_r2) Hr). Qed.

(** ** Every rule of the table is a typed program (at any O with the three rows) *)
Definition declares_rulesF (O : Combination) : Prop :=
  O @ rule0F_nm @r tp O ==> Sm D_rule0F /\ O @ rule1F_nm @r tp O ==> Sm D_rule1F /\
  O @ rule2F_nm @r tp O ==> Sm D_rule2F.

Theorem every_ruleF_typed : forall O, declares_rulesF O ->
  forall n P p1 p2 J, ruleV4 (tg n) P = RJ p1 p2 J ->
  (p1 = Lf -> tp O @ 'label[rule0F_nm] @r Sg (Fk (tg n) P) ==> Sm (Pf J)) /\
  (p2 = Lf -> forall J1, premOK p1 J1 = true ->
     tp O @ 'label[rule1F_nm] @r (Sg (Fk (tg n) P) '* Pf J1) ==> Sm (Pf J)) /\
  (forall J1 J2, premOK p1 J1 = true -> premOK p2 J2 = true ->
     tp O @ 'label[rule2F_nm] @r (Sg (Fk (tg n) P) '* (Pf J1 '* Pf J2)) ==> Sm (Pf J)).
Proof.
  intros O (H0 & H1 & H2) n P p1 p2 J E. split; [|split].
  - intros E1. pose proof (rule_arity _ _ _ _ _ E E1) as E2. subst p1 p2. exact (rule0F_type O H0 _ _ _ E).
  - intros E2 J1 K1. subst p2. exact (rule1F_type O H1 _ _ _ _ _ E K1).
  - intros J1 J2 K1 K2. exact (rule2F_type O H2 _ _ _ _ _ _ _ E K1 K2).
Qed.

Theorem every_ruleF_exact : forall O, declares_rulesF O -> forall t P J1 J2,
  tp O @ 'label[rule0F_nm] @r Sg (Fk t P) ==> verdictF (chkH Lf (rnode t P Lf Lf)) /\
  tp O @ 'label[rule1F_nm] @r (Sg (Fk t P) '* Pf J1) ==> verdictF (chkH (L1 J1) (rnode t P (hole 0) Lf)) /\
  tp O @ 'label[rule2F_nm] @r (Sg (Fk t P) '* (Pf J1 '* Pf J2))
    ==> verdictF (chkH (L2 J1 J2) (rnode t P (hole 0) (hole 1))).
Proof.
  intros O (H0 & H1 & H2) t P J1 J2.
  exact (conj (rule0F_exact O H0 t P) (conj (rule1F_exact O H1 t P J1) (rule2F_exact O H2 t P J1 J2))).
Qed.

(** ** A local ontology: Pf, Sg and the three rows (the full one is stage 5) *)
Definition rows_R : list (Combination * Combination) :=
  [(rule0F_nm, D_rule0F); (rule1F_nm, D_rule1F); (rule2F_nm, D_rule2F)].
Definition O_R : Combination := alt O_Pf (rows rows_R).

Lemma rows_R_stem : forall n D, In (n, D) rows_R -> exists k, n = Nat.iter k Sm Lf.
Proof.
  intros n D H. unfold rows_R in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as <- _; eexists; reflexivity|]); contradiction.
Qed.
Lemma rows_R_partial : forall n, exists p, rows rows_R @ n ==> p.
Proof. intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_R n Lf)) as [p [Hp _]]. eexists; exact Hp. Qed.

Lemma O_R_inv : forall n a D, O_R @ n @r a ==> Sm D ->
  (exists r, n = Fk pf_nm r /\ D = D_Pf r) \/ (exists x, n = Fk sg_nm x /\ D = D_Sg) \/ lookup rows_R n = Some D.
Proof.
  intros n a D H. unfold O_R in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - injection E as <-. destruct (O_Pf_inv _ _ _ H1) as [A|A]; [left; exact A|right; left; exact A].
  - right; right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_R n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Lemma O_R_row : forall n D, lookup rows_R n = Some D -> O_R @ n @r tp O_R ==> Sm D.
Proof.
  intros n D H. destruct (rows_R_stem n D (r89.lookup_In _ _ _ H)) as [k ->].
  unfold O_R. apply alt_none.
  - unfold O_Pf. apply alt_none; [apply pf_entry_miss|apply sg_entry_miss]; destruct k; reflexivity.
  - pose proof (rows_spec rows_R (Nat.iter k Sm Lf) (tp O_R)) as Rr. rewrite H in Rr. exact Rr.
Qed.

Lemma lookup_R_fork : forall h r, lookup rows_R (Fk h r) = None.
Proof.
  intros h r. destruct (lookup rows_R (Fk h r)) as [D|] eqn:E; [|reflexivity].
  destruct (rows_R_stem _ _ (r89.lookup_In _ _ _ E)) as [k Hk]. destruct k; discriminate Hk.
Qed.

Theorem O_R_declares : declares_Pf O_R /\ declares_Sg O_R /\ declares_rulesF O_R.
Proof.
  destruct O_Pf_declares as [HP0 HS0].
  split; [|split].
  - intros r D. split.
    + intros H. destruct (O_R_inv _ _ _ H) as [[r' [E ->]]|[[x [E _]]|E]].
      * injection E as ->. reflexivity.
      * destruct (pf_sg_names r x); exact E.
      * rewrite lookup_R_fork in E. discriminate.
    + intros ->. unfold O_R. apply alt_some; [|apply rows_R_partial].
      unfold O_Pf. apply alt_some; [apply pf_entry_hit|].
      pose proof (get_par_spec sg_nm (Fk pf_nm r)) as Hp; cbn [par_of] in Hp.
      destruct (combination_eq_dec sg_nm pf_nm) as [E|_]; [vm_compute in E; discriminate E|]; cbn [opt] in Hp.
      eexists. unfold sg_entry. run.
  - intros x D. split.
    + intros H. destruct (O_R_inv _ _ _ H) as [[r [E _]]|[[x' [_ ->]]|E]]; [|reflexivity|].
      * destruct (pf_sg_names r x); exact (eq_sym E).
      * rewrite lookup_R_fork in E. discriminate.
    + intros ->. unfold O_R. apply alt_some; [|apply rows_R_partial].
      unfold O_Pf. apply alt_none; [apply pf_entry_miss|apply sg_entry_hit].
      cbn [par_of]. destruct (combination_eq_dec pf_nm sg_nm) as [E|_]; [vm_compute in E; discriminate E|reflexivity].
  - split; [|split]; apply O_R_row; reflexivity.
Qed.

Theorem O_R_sound : ontology_sound O_R.
Proof.
  destruct O_R_declares as [HP [HS _]].
  intros n D H. destruct (O_R_inv _ _ _ H) as [[r [-> ->]]|[[x [-> ->]]|HL]];
    [apply pf_decl_sound|apply sg_decl_sound|].
  destruct (rulesF_sound O_R HP HS) as (R0 & R1 & R2).
  apply r89.lookup_In in HL. unfold rows_R in HL. cbn [In] in HL.
  repeat (destruct HL as [HL|HL]; [injection HL as <- <-|]); [exact R0|exact R1|exact R2|contradiction].
Qed.

(** ** Examples at O_R (r118's, with the parameter as a singleton) *)
Section Examples.
Let HP : declares_Pf O_R := proj1 O_R_declares.
Let HS : declares_Sg O_R := proj1 (proj2 O_R_declares).
Let R0 : O_R @ rule0F_nm @r tp O_R ==> Sm D_rule0F := proj1 (proj2 (proj2 O_R_declares)).
Let R1 : O_R @ rule1F_nm @r tp O_R ==> Sm D_rule1F := proj1 (proj2 (proj2 (proj2 O_R_declares))).
Let R2 : O_R @ rule2F_nm @r tp O_R ==> Sm D_rule2F := proj2 (proj2 (proj2 (proj2 O_R_declares))).

Lemma sg_typedR : forall X, infer O_R @ sg X ==> Sm (Sg X).
Proof. intros X. apply (sg_typed_one O_R HS). Qed.
Lemma p_x0_typedR : infer O_R @ p_x0 ==> Sm (Pf J_x0).
Proof. apply (Pf_intro_O O_R HP HS); [exact cert_x0_check4|reflexivity]. Qed.
Definition J_one : Combination := TotJ sU r100.one_map sN.
Definition p_oneF : Combination := 'tagged[sg r113.c_one, Fk pf_nm J_one].
Lemma p_one_typedR : infer O_R @ p_oneF ==> Sm (Pf J_one).
Proof. apply (Pf_intro_O O_R HP HS); [exact r113.c_one_check4|reflexivity]. Qed.

(** reflexivity at plus0N: rule 0, no premise *)
Definition p_reflF : Combination :=
  'tagged[sg (sub Lf (rnode (tg 0) (r99.tup [sN; r102.plus0N]) Lf Lf)), Fk pf_nm r118.J_refl].
Lemma reflF_eval : rule0F_prf @ sg r118.X_refl ==> p_reflF.
Proof.
  pose proof (rule0F_eval (tg 0) (r99.tup [sN; r102.plus0N])) as E.
  rewrite (chk_rnode_ok Lf _ _ Lf Lf Lf Lf r118.J_refl r118.rule_refl eq_refl eq_refl) in E. exact E.
Qed.
Lemma reflF_type : tp O_R @ 'label[rule0F_nm] @r Sg r118.X_refl ==> Sm (Pf r118.J_refl).
Proof. exact (rule0F_type O_R R0 _ _ _ r118.rule_refl). Qed.
Theorem reflF_example : infer_expression O_R @ (rule0F_prf @ sg r118.X_refl) ==> Sm (Pf r118.J_refl) /\
  rule0F_prf @ sg r118.X_refl ==> p_reflF /\ infer O_R @ p_reflF ==> Sm (Pf r118.J_refl).
Proof.
  split; [|split; [exact reflF_eval|]].
  - eapply ie_fork; [apply ie_stem, (rule0F_typed O_R HS R0)|apply ie_stem, sg_typedR|exact reflF_type].
  - eapply (tp_sound O_R O_R_sound); [apply (rule0F_typed O_R HS R0)|apply sg_typedR|exact reflF_type|exact reflF_eval].
Qed.

(** congruence: rule 4 (congSR); premise x = x + 0 *)
Definition p_congF : Combination :=
  'tagged[sg (sub (Fk r102.cert_x0' Lf) (rnode (tg 4) r118.P_cong (hole 0) Lf)), Fk pf_nm r118.J_cong].
Lemma congF_eval : rule1F_prf @ (sg (Fk (tg 4) r118.P_cong) '* p_x0) ==> p_congF.
Proof.
  pose proof (rule1F_eval (tg 4) r118.P_cong r102.cert_x0' J_x0) as E.
  rewrite (chk_rnode_ok (L1 J_x0) (tg 4) r118.P_cong (hole 0) Lf _ _ r118.J_cong r118.rule_cong (premOK_self _) eq_refl) in E.
  exact E.
Qed.
Lemma congF_type : tp O_R @ 'label[rule1F_nm] @r (Sg (Fk (tg 4) r118.P_cong) '* Pf J_x0) ==> Sm (Pf r118.J_cong).
Proof. exact (rule1F_type O_R R1 _ _ _ _ _ r118.rule_cong (premOK_self _)). Qed.
Theorem congF_example :
  infer_expression O_R @ (rule1F_prf @ (sg (Fk (tg 4) r118.P_cong) '* p_x0)) ==> Sm (Pf r118.J_cong) /\
  rule1F_prf @ (sg (Fk (tg 4) r118.P_cong) '* p_x0) ==> p_congF /\ infer O_R @ p_congF ==> Sm (Pf r118.J_cong).
Proof.
  assert (A : infer O_R @ (sg (Fk (tg 4) r118.P_cong) '* p_x0) ==> Sm (Sg (Fk (tg 4) r118.P_cong) '* Pf J_x0))
    by (apply pair_typed; [apply sg_typedR|exact p_x0_typedR]).
  split; [|split; [exact congF_eval|]].
  - eapply ie_fork; [apply ie_stem, (rule1F_typed O_R HS R1)|apply ie_stem, A|exact congF_type].
  - eapply (tp_sound O_R O_R_sound); [apply (rule1F_typed O_R HS R1)|exact A|exact congF_type|exact congF_eval].
Qed.

(** a law: rule 11 (fstpr); premise one_map total U -> N *)
Definition p_fstF : Combination :=
  'tagged[sg (sub (Fk r113.c_one Lf) (rnode (tg 11) r118.P_fst (hole 0) Lf)), Fk pf_nm r118.J_fst].
Lemma fstF_eval : rule1F_prf @ (sg (Fk (tg 11) r118.P_fst) '* p_oneF) ==> p_fstF.
Proof.
  pose proof (rule1F_eval (tg 11) r118.P_fst r113.c_one J_one) as E.
  rewrite (chk_rnode_ok (L1 J_one) (tg 11) r118.P_fst (hole 0) Lf _ _ r118.J_fst r118.rule_fst (premOK_self _) eq_refl) in E.
  exact E.
Qed.
Lemma fstF_type : tp O_R @ 'label[rule1F_nm] @r (Sg (Fk (tg 11) r118.P_fst) '* Pf J_one) ==> Sm (Pf r118.J_fst).
Proof. exact (rule1F_type O_R R1 _ _ _ _ _ r118.rule_fst (premOK_self _)). Qed.
Theorem lawF_example :
  infer_expression O_R @ (rule1F_prf @ (sg (Fk (tg 11) r118.P_fst) '* p_oneF)) ==> Sm (Pf r118.J_fst) /\
  rule1F_prf @ (sg (Fk (tg 11) r118.P_fst) '* p_oneF) ==> p_fstF /\ infer O_R @ p_fstF ==> Sm (Pf r118.J_fst).
Proof.
  assert (A : infer O_R @ (sg (Fk (tg 11) r118.P_fst) '* p_oneF) ==> Sm (Sg (Fk (tg 11) r118.P_fst) '* Pf J_one))
    by (apply pair_typed; [apply sg_typedR|exact p_one_typedR]).
  split; [|split; [exact fstF_eval|]].
  - eapply ie_fork; [apply ie_stem, (rule1F_typed O_R HS R1)|apply ie_stem, A|exact fstF_type].
  - eapply (tp_sound O_R O_R_sound); [apply (rule1F_typed O_R HS R1)|exact A|exact fstF_type|exact fstF_eval].
Qed.

(** two premises: rule 26 (tpr) *)
Definition p_tprF : Combination :=
  'tagged[sg (sub (Fk r113.c_one (Fk r113.c_one Lf)) (rnode (tg 26) r118.P_tpr (hole 0) (hole 1))), Fk pf_nm r118.J_tpr].
Lemma tprF_eval : rule2F_prf @ (sg (Fk (tg 26) r118.P_tpr) '* (p_oneF '* p_oneF)) ==> p_tprF.
Proof.
  pose proof (rule2F_eval (tg 26) r118.P_tpr r113.c_one J_one r113.c_one J_one) as E.
  rewrite (chk_rnode_ok (L2 J_one J_one) (tg 26) r118.P_tpr (hole 0) (hole 1) _ _ r118.J_tpr r118.rule_tpr
    (premOK_self _) (premOK_self _)) in E.
  exact E.
Qed.
Lemma tprF_type : tp O_R @ 'label[rule2F_nm] @r (Sg (Fk (tg 26) r118.P_tpr) '* (Pf J_one '* Pf J_one))
  ==> Sm (Pf r118.J_tpr).
Proof. exact (rule2F_type O_R R2 _ _ _ _ _ _ _ r118.rule_tpr (premOK_self _) (premOK_self _)). Qed.
Theorem tprF_example :
  infer_expression O_R @ (rule2F_prf @ (sg (Fk (tg 26) r118.P_tpr) '* (p_oneF '* p_oneF))) ==> Sm (Pf r118.J_tpr) /\
  rule2F_prf @ (sg (Fk (tg 26) r118.P_tpr) '* (p_oneF '* p_oneF)) ==> p_tprF /\
  infer O_R @ p_tprF ==> Sm (Pf r118.J_tpr).
Proof.
  assert (A : infer O_R @ (sg (Fk (tg 26) r118.P_tpr) '* (p_oneF '* p_oneF))
    ==> Sm (Sg (Fk (tg 26) r118.P_tpr) '* (Pf J_one '* Pf J_one)))
    by (apply pair_typed; [apply sg_typedR|apply pair_typed; exact p_one_typedR]).
  split; [|split; [exact tprF_eval|]].
  - eapply ie_fork; [apply ie_stem, (rule2F_typed O_R HS R2)|apply ie_stem, A|exact tprF_type].
  - eapply (tp_sound O_R O_R_sound); [apply (rule2F_typed O_R HS R2)|exact A|exact tprF_type|exact tprF_eval].
Qed.

(** refusals: rule0F at sym (which has a premise); rule2F at trans with mismatched middles *)
Theorem rule0F_sym_refused : tp O_R @ 'label[rule0F_nm] @r Sg (Fk (tg 1) (r99.tup [sN; 'I; r102.plus0N])) ==> Lf.
Proof. apply (rule0F_refuses O_R R0). vm_compute. reflexivity. Qed.
Theorem rule2F_trans_refused : tp O_R @ 'label[rule2F_nm] @r
  (Sg (Fk (tg 2) (r99.tup [sN; 'I; r102.plus0N; r102.plus0N])) '* (Pf J_x0 '* Pf J_x0)) ==> Lf.
Proof. apply (rule2F_refuses O_R R2). vm_compute. reflexivity. Qed.
End Examples.

From Stdlib Require Import NArith.
Eval vm_compute in [r99.nsize gRF0; r99.nsize gRF1; r99.nsize gRF2; r99.nsize (CRF2 tm_r2); r99.nsize (geRF2 tm_r2)].

Definition r122_results := (gRF0_eval, gRF1_eval, gRF2_eval, geRF0_ok, geRF1_ok, geRF2_ok,
  gRF0_decl_sound, gRF1_decl_sound, gRF2_decl_sound, gRF0_type, gRF1_type, gRF2_type, rulesF_sound,
  (rule0F_exact, rule1F_exact, rule2F_exact, rule0F_type, rule1F_type, rule2F_type,
   rule0F_refuses, rule1F_refuses, rule2F_refuses),
  (rule0F_eval, rule1F_eval, rule2F_eval, rule0F_typed, rule1F_typed, rule2F_typed),
  every_ruleF_typed, every_ruleF_exact, O_R_declares, O_R_sound,
  (reflF_example, congF_example, lawF_example, tprF_example, rule0F_sym_refused, rule2F_trans_refused)).
Print Assumptions r122_results.
