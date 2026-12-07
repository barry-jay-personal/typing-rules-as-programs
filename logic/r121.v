(** * r121 (2026-12-05): rule templates and generators, flat (DESIGN_FLAT stage 3, on src_type42).
    As r111, for the family Pf of r120 (name raw, carrier sg c):
    - a carrier is a fixed body composed with the template held as a singleton constant,
      CtF tm = comp gF (pr (K1 (sg tm)) I); the body holds the rule table as the constant
      sg tableT4; both are read at run time by sg_read (r119);
    - the carrier reads each argument certificate from the argument's carrier, raw, and
      fills the template's holes with them (sub, no quoting);
    - the eliminator reads each J_i raw from the argument type Pf J_i;
    - the guard is guard1 (sty (CtF tm)); the carrier is pinned by sg_unique (r119).
    The templates (tm_sym ... tm_mp) and what they compute (T_sym ... T_mp) are r111's, unchanged. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110 r111 r119 r120.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation St := BigStep.updates.stem_of.
Local Notation get_s := BigStep.updates.get_s.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].

(** ** Filling holes, raw *)
Fixpoint sub (xs c : Combination) : Combination :=
  match c with
  | Fk Lf i => nthP i xs
  | Fk (Sm t) (Fk P (Fk c1 c2)) => Fk (Sm t) (Fk P (Fk (sub xs c1) (sub xs c2)))
  | _ => c
  end.

Theorem chk_sub : forall Xs L, (forall i, chkS4 (nthP i Xs) = nthP i L) ->
  forall c, chkS4 (sub Xs c) = chkH L c.
Proof.
  intros Xs L K. fix IH 1. intros c.
  destruct c as [|u|h d]; [reflexivity|reflexivity|].
  destruct h as [|t|hx hy]; [exact (K d)| |reflexivity].
  destruct d as [|u|P cs]; [reflexivity|reflexivity|].
  destruct cs as [|u|c1 c2]; [reflexivity|reflexivity|].
  cbn [sub]. unfold chkS4. rewrite !chkH_rule.
  change (chkH Lf (sub Xs c1)) with (chkS4 (sub Xs c1)).
  change (chkH Lf (sub Xs c2)) with (chkS4 (sub Xs c2)).
  rewrite (IH c1), (IH c2). reflexivity.
Qed.

Definition sub_body : Combination := Eval cbv -[nthQ1] in to_tree
  (star "self" (star "a" (case3 (Ref "a") none "u" none "xs" "c"
    (case3 (Ref "c") (Val Lf) "u" (Ref "c") "h" "d"
     (case3 (Ref "h") (Val nthQ1 @@ fk (Ref "d") (Ref "xs")) "t"
       (case3 (Ref "d") (Ref "c") "u" (Ref "c") "P" "cs"
         (case3 (Ref "cs") (Ref "c") "u" (Ref "c") "c1" "c2"
           (fk (sm (Ref "t"))
               (fk (Ref "P") (fk (Ref "self" @@ fk (Ref "xs") (Ref "c1")) (Ref "self" @@ fk (Ref "xs") (Ref "c2")))))))
       "p" "q" (Ref "c")))))).
Definition subF : Combination := Z sub_body.
Theorem subF_ok : forall xs c, subF @ Fk xs c ==> sub xs c.
Proof.
  intros xs. fix IH 1. intros c. apply Z_unfold; fold subF.
  destruct c as [|u|h d]; [unfold sub_body; run|unfold sub_body; run|].
  destruct h as [|t|hx hy].
  - pose proof (nthQ1_ok d xs) as N. cbn [sub]. unfold sub_body; run.
  - destruct d as [|u|P cs]; [unfold sub_body; run|unfold sub_body; run|].
    destruct cs as [|u|c1 c2]; [unfold sub_body; run|unfold sub_body; run|].
    pose proof (IH c1) as C1. pose proof (IH c2) as C2.
    cbn [sub]. unfold sub_body; run.
  - unfold sub_body; run.
Qed.

(** ** Reading a proof value: tagged[sg c, Fk h J] *)
Definition R4t (t : Term) : Term := Val get_r @@ (Val get_r @@ (Val get_r @@ (Val get_r @@ t))).
Definition CVt (t : Term) : Term := Val sg_read @@ (Val get_r @@ (Val get_s @@ (Val get_l @@ t))).

Lemma tagged_R4F : forall f nm r, exists a b c, get_r @ 'tagged[f, Fk nm r] ==> a /\ get_r @ a ==> b /\
  get_r @ b ==> c /\ get_r @ c ==> r.
Proof.
  intros f nm r.
  pose proof (get_r_spec ('tagged[f, Fk nm r])) as R1; cbn [Ro] in R1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk nm r)])) as R2; cbn [Ro] in R2.
  pose proof (get_r_spec ('K1 (Fk nm r))) as R3'; cbn [Ro] in R3'.
  pose proof (get_r_spec (Fk nm r)) as R4'; cbn [Ro] in R4'.
  do 3 eexists. split; [exact R1|split; [exact R2|split; [exact R3'|exact R4']]].
Qed.
Lemma tagged_CV : forall c t, exists a b d, get_l @ 'tagged[sg c, t] ==> a /\ get_s @ a ==> b /\
  get_r @ b ==> d /\ sg_read @ d ==> c.
Proof.
  intros c t.
  pose proof (get_l_spec ('tagged[sg c, t])) as L1; cbn [Lo] in L1.
  pose proof (get_s_spec (Sm ('K1 (sg c)))) as L2; cbn [St] in L2.
  pose proof (get_r_spec ('K1 (sg c))) as L3; cbn [Ro] in L3.
  pose proof (sg_read_ok c) as L4.
  do 3 eexists. split; [exact L1|split; [exact L2|split; [exact L3|exact L4]]].
Qed.

(** ** The carrier body: argument sg tm '* v *)
Definition sgtab : Combination := sg tableT4.
Lemma sgtab_read : sg_read @ sgtab ==> tableT4. Proof. apply sg_read_ok. Qed.

Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged.

Definition gF1 : Combination := Eval cbv -[extQ4_1 chkHF subF sg_read get_r get_l get_s pf_nm sg_nm sgtab] in
  to_tree (star "a"
   ((star "tm" (star "v"
      ((star "L"
         ((star "c"
            (BigStep.updates.tagger_t (fk (Val pf_nm)
               (Val chkHF @@ fk (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "c")) (fk (Ref "L") (Ref "c"))))
              @@ (BigStep.updates.tagger_t (fk (Val sg_nm)
                    (Val subF @@ fk (fk (CVt (Ref "v")) (Val Lf)) (Ref "c"))) @@ Val 'K)))
          @@ (Val extQ4_1 @@ fk (Ref "tm") (Ref "L"))))
       @@ fk (R4t (Ref "v")) (Val Lf))))
    @@ (Val sg_read @@ (Val 'fst @@ Ref "a")) @@ (Val 'snd @@ Ref "a"))).

Definition gF2 : Combination := Eval cbv -[extQ4_1 chkHF subF sg_read get_r get_l get_s pf_nm sg_nm sgtab] in
  to_tree (star "a"
   ((star "tm" (star "p" (star "q"
      ((star "L"
         ((star "c"
            (BigStep.updates.tagger_t (fk (Val pf_nm)
               (Val chkHF @@ fk (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "c")) (fk (Ref "L") (Ref "c"))))
              @@ (BigStep.updates.tagger_t (fk (Val sg_nm)
                    (Val subF @@ fk (fk (CVt (Ref "p")) (fk (CVt (Ref "q")) (Val Lf))) (Ref "c"))) @@ Val 'K)))
          @@ (Val extQ4_1 @@ fk (Ref "tm") (Ref "L"))))
       @@ fk (R4t (Ref "p")) (fk (R4t (Ref "q")) (Val Lf))))))
    @@ (Val sg_read @@ (Val 'fst @@ Ref "a")) @@ (Val 'fst @@ (Val 'snd @@ Ref "a")) @@ (Val 'snd @@ (Val 'snd @@ Ref "a")))).

Lemma gF1_eval : forall tm c1 J1,
  gF1 @ (sg tm '* 'tagged[sg c1, Fk pf_nm J1])
    ==> 'tagged[sg (sub (Fk c1 Lf) (extT4 tm (L1 J1))), Fk pf_nm (chkH (L1 J1) (extT4 tm (L1 J1)))].
Proof.
  intros tm c1 J1. set (L := L1 J1). set (c := extT4 tm L).
  pose proof (fst_pair (sg tm) ('tagged[sg c1, Fk pf_nm J1])) as F1.
  pose proof (snd_pair (sg tm) ('tagged[sg c1, Fk pf_nm J1])) as F2.
  pose proof (sg_read_ok tm) as D0.
  destruct (tagged_R4F (sg c1) pf_nm J1) as (a & b & c' & G1 & G2 & G3 & G4).
  destruct (tagged_CV c1 (Fk pf_nm J1)) as (a1 & b1 & d1 & V1 & V2 & V3 & V4).
  pose proof (extQ4_1_ok tm L) as E. fold c in E.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 L c) as K. change (chkHt tableT4 L c) with (chkH L c) in K.
  pose proof (subF_ok (Fk c1 Lf) c) as S.
  unfold gF1, L, L1, sg in *. run.
Qed.

Lemma gF2_eval : forall tm c1 J1 c2 J2,
  gF2 @ (sg tm '* ('tagged[sg c1, Fk pf_nm J1] '* 'tagged[sg c2, Fk pf_nm J2]))
    ==> 'tagged[sg (sub (Fk c1 (Fk c2 Lf)) (extT4 tm (L2 J1 J2))), Fk pf_nm (chkH (L2 J1 J2) (extT4 tm (L2 J1 J2)))].
Proof.
  intros tm c1 J1 c2 J2. set (L := L2 J1 J2). set (c := extT4 tm L).
  set (v := 'tagged[sg c1, Fk pf_nm J1] '* 'tagged[sg c2, Fk pf_nm J2]).
  pose proof (fst_pair (sg tm) v) as F1. pose proof (snd_pair (sg tm) v) as F2.
  pose proof (fst_pair ('tagged[sg c1, Fk pf_nm J1]) ('tagged[sg c2, Fk pf_nm J2])) as F3.
  pose proof (snd_pair ('tagged[sg c1, Fk pf_nm J1]) ('tagged[sg c2, Fk pf_nm J2])) as F4.
  unfold v in *.
  pose proof (sg_read_ok tm) as D0.
  destruct (tagged_R4F (sg c1) pf_nm J1) as (a & b & c' & G1 & G2 & G3 & G4).
  destruct (tagged_R4F (sg c2) pf_nm J2) as (a' & b' & c1' & H1 & H2 & H3 & H4).
  destruct (tagged_CV c1 (Fk pf_nm J1)) as (e1 & f1 & d1 & V1 & V2 & V3 & V4).
  destruct (tagged_CV c2 (Fk pf_nm J2)) as (e2 & f2 & d2 & W1 & W2 & W3 & W4).
  pose proof (extQ4_1_ok tm L) as E. fold c in E.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 L c) as K. change (chkHt tableT4 L c) with (chkH L c) in K.
  pose proof (subF_ok (Fk c1 (Fk c2 Lf)) c) as S.
  unfold gF2, L, L2, sg in *. run.
Qed.

(** The carrier of a template, and its type *)
Definition CtF1 (tm : Combination) : Combination := comp gF1 (pr ('K1 (sg tm)) 'I).
Definition CtF2 (tm : Combination) : Combination := comp gF2 (pr ('K1 (sg tm)) 'I).

Lemma gF1_ok : sg_ok gF1 = true. Proof. vm_compute. reflexivity. Qed.
Lemma gF2_ok : sg_ok gF2 = true. Proof. vm_compute. reflexivity. Qed.

Lemma sg_ok_comp_pr : forall g q, sg_ok (comp g (pr ('K1 (sg q)) 'I)) = sg_ok g /\
  sty (comp g (pr ('K1 (sg q)) 'I)) = comp (sty g) (pr ('K1 (Sg q)) 'I).
Proof.
  intros g q. unfold comp, pr. cbn.
  destruct (sg_ok g); split; reflexivity.
Qed.
Lemma CtF1_ok : forall tm, sg_ok (CtF1 tm) = true.
Proof. intros tm. unfold CtF1. rewrite (proj1 (sg_ok_comp_pr _ _)). exact gF1_ok. Qed.
Lemma CtF2_ok : forall tm, sg_ok (CtF2 tm) = true.
Proof. intros tm. unfold CtF2. rewrite (proj1 (sg_ok_comp_pr _ _)). exact gF2_ok. Qed.

Lemma CtF_eval : forall g tm v w, g @ (sg tm '* v) ==> w -> comp g (pr ('K1 (sg tm)) 'I) @ v ==> w.
Proof.
  intros g tm v w H. apply comp_iff. exists (sg tm '* v). split; [|exact H].
  apply pr_iff. exists (sg tm), v. split; [apply K_iff; reflexivity|split; [apply I_iff; reflexivity|reflexivity]].
Qed.

(** ** The eliminators: J_i read raw from the argument types *)
Definition geF1 (tm : Combination) : Combination :=
  Eval cbv -[equal extQ4_1 chkHF get_r get_l pf_nm tableT4] in
  to_tree (star "n" (star "a" (star "U"
   ((star "r"
      ((star "L"
         ((star "R"
            (Val equal @@ Ref "U" @@ BigStep.updates.lab (fk (Val pf_nm) (Ref "r"))
              @@ (case3 (Ref "R") (Val Lf) "u" (Val Lf) "x" "y"
                    (sm (BigStep.updates.lab (fk (Val pf_nm) (Ref "R")))))
              @@ Val Lf))
          @@ (Val chkHF @@ fk (Val tableT4) (fk (Ref "L") (Val extQ4_1 @@ fk (Val tm) (Ref "L"))))))
       @@ fk (Ref "r") (Val Lf)))
    @@ R3 (Ref "U"))))).

Definition gEF1 (tm U : Combination) : Combination :=
  let J1 := R3c U in let L := L1 J1 in let R := chkH L (extT4 tm L) in
  if combination_eq_dec U (Pf J1) then
    match R with Fk _ _ => Sm (Pf R) | _ => Lf end
  else Lf.

Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.

Lemma geF1_ok : forall tm m a U, geF1 tm @ m @r a @r U ==> gEF1 tm U.
Proof.
  intros tm m a U. unfold gEF1, R3c, Pf.
  pose proof (get_r_spec U) as G1. pose proof (get_r_spec (Ro U)) as G2. pose proof (get_r_spec (Ro (Ro U))) as G3.
  set (r := Ro (Ro (Ro U))) in *.
  set (L := L1 r).
  pose proof (extQ4_1_ok tm L) as E.
  pose proof (chkHF_ok tableT4 L (extT4 tm L)) as K. change (chkHt tableT4 L (extT4 tm L)) with (chkH L (extT4 tm L)) in K.
  pose proof (equal_bt U ('label[Fk pf_nm r])) as E1. sp2 E1.
  destruct (chkH L (extT4 tm L)) as [|u0|xa ya] eqn:ER.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geF1, L, L1 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geF1, L, L1 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geF1, L, L1 in *; run.
Qed.

Definition geF2 (tm : Combination) : Combination :=
  Eval cbv -[equal extQ4_1 chkHF get_r get_l get_s pf_nm tableT4] in
  to_tree (star "n" (star "a" (star "U"
   ((star "r1" (star "r2"
      ((star "L"
         ((star "R"
            (Val equal @@ Ref "U" @@ (BigStep.updates.lab (fk (Val pf_nm) (Ref "r1")) ''* BigStep.updates.lab (fk (Val pf_nm) (Ref "r2")))
              @@ (case3 (Ref "R") (Val Lf) "u" (Val Lf) "x" "y"
                    (sm (BigStep.updates.lab (fk (Val pf_nm) (Ref "R")))))
              @@ Val Lf))
          @@ (Val chkHF @@ fk (Val tableT4) (fk (Ref "L") (Val extQ4_1 @@ fk (Val tm) (Ref "L"))))))
       @@ fk (Ref "r1") (fk (Ref "r2") (Val Lf)))))
    @@ XU1 @@ XU2)))).

Definition gEF2 (tm U : Combination) : Combination :=
  let J1 := R3c (PU1 U) in let J2 := R3c (PU2 U) in
  let L := L2 J1 J2 in let R := chkH L (extT4 tm L) in
  if combination_eq_dec U (Pf J1 '* Pf J2) then
    match R with Fk _ _ => Sm (Pf R) | _ => Lf end
  else Lf.

Lemma geF2_ok : forall tm m a U, geF2 tm @ m @r a @r U ==> gEF2 tm U.
Proof.
  intros tm m a U. unfold gEF2, PU1, PU2, R3c, Pf.
  set (P0 := match Lo U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (Lo U)) as A2.
  assert (A2b : get_s @ Lo U ==> P0) by (unfold P0; destruct (Lo U); exact A2). clear A2.
  pose proof (get_r_spec P0) as A3. pose proof (get_r_spec (Ro P0)) as A4.
  pose proof (get_r_spec (Ro (Ro P0))) as A5. pose proof (get_r_spec (Ro (Ro (Ro P0)))) as A6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro P0))))) as A7.
  pose proof (get_r_spec U) as B3. pose proof (get_r_spec (Ro U)) as B4.
  pose proof (get_r_spec (Ro (Ro U))) as B5. pose proof (get_r_spec (Ro (Ro (Ro U)))) as B6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro U))))) as B7.
  set (r1 := Ro (Ro (Ro (Ro (Ro P0))))) in *. set (r2 := Ro (Ro (Ro (Ro (Ro U))))) in *.
  set (L := L2 r1 r2).
  pose proof (extQ4_1_ok tm L) as E.
  pose proof (chkHF_ok tableT4 L (extT4 tm L)) as K. change (chkHt tableT4 L (extT4 tm L)) with (chkH L (extT4 tm L)) in K.
  pose proof (equal_bt U ('label[Fk pf_nm r1] '* 'label[Fk pf_nm r2])) as E1. sp2 E1.
  destruct (chkH L (extT4 tm L)) as [|u0|xa ya] eqn:ER.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geF2, L, L2 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geF2, L, L2 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geF2, L, L2 in *; run.
Qed.

Definition D_F1 (tm : Combination) : Combination := guard1 (sty (CtF1 tm)) '* geF1 tm.
Definition D_F2 (tm : Combination) : Combination := guard1 (sty (CtF2 tm)) '* geF2 tm.

(** ** Soundness, whatever the template, at any O declaring Pf and Sg *)
Section GenSound.
Variable O : Combination.
Hypothesis HP : declares_Pf O.
Hypothesis HS : declares_Sg O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Lemma tmplF_result : forall xs L R c, (forall i, chkS4 (nthP i xs) = nthP i L) ->
  chkH L c = R -> isFk R = true -> 'tagged[sg (sub xs c), Fk pf_nm R] : Pf R.
Proof.
  intros xs L R c HL HR Hf. apply (Pf_intro_O O HP HS); [|exact Hf].
  rewrite (chk_sub xs L HL c). exact HR.
Qed.

Lemma carrier_pinned : forall tm C c ct, guard_of @ (guard1 (sty ct) '* tm) @r C ==> 'K -> sg_ok ct = true ->
  c : C -> c = ct.
Proof.
  intros tm C c ct HC Hok Hc.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec (sty ct) C)) as E.
  destruct (combination_eq_dec (sty ct) C) as [<-|]; [|discriminate].
  exact (sg_unique O HS ct c Hok Hc).
Qed.

Theorem gF1_decl_sound : forall tm nm, decl_sound O nm (D_F1 tm).
Proof.
  intros tm nm k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned _ _ _ _ HC (CtF1_ok tm) Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (geF1_ok _ _ _ U)) as EU.
  unfold gEF1 in EU. cbv zeta in EU. set (J1 := R3c U) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (chkH (L1 J1) (extT4 tm (L1 J1))) as [|u|x0 y0] eqn:ER; [discriminate|discriminate|].
  injection EU as EV. subst V. rewrite HU in Hv.
  destruct (Pf_holds_sg O HP HS v J1 Hv) as [c1 [-> [Hc1 _]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (CtF_eval _ _ _ _ (gF1_eval tm c1 J1))) as ->.
  rewrite ER.
  apply (tmplF_result (Fk c1 Lf) (L1 J1)); [|exact ER|reflexivity].
  intros i. destruct i as [|j|]; cbn [nthP Lo Ro]; [exact Hc1|rewrite !nthP_Lf; reflexivity|reflexivity].
Qed.

Theorem gF2_decl_sound : forall tm nm, decl_sound O nm (D_F2 tm).
Proof.
  intros tm nm k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned _ _ _ _ HC (CtF2_ok tm) Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (geF2_ok _ _ _ U)) as EU.
  unfold gEF2 in EU. cbv zeta in EU. set (J1 := R3c (PU1 U)) in *. set (J2 := R3c (PU2 U)) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (chkH (L2 J1 J2) (extT4 tm (L2 J1 J2))) as [|u|x0 y0] eqn:ER; [discriminate|discriminate|].
  injection EU as EV. subst V. rewrite HU in Hv.
  destruct (pair_type_inv O v _ _ Hv) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (Pf_holds_sg O HP HS v1 J1 Hv1) as [c1 [-> [Hc1 _]]].
  destruct (Pf_holds_sg O HP HS v2 J2 Hv2) as [c2 [-> [Hc2 _]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (CtF_eval _ _ _ _ (gF2_eval tm c1 J1 c2 J2))) as ->.
  rewrite ER.
  apply (tmplF_result (Fk c1 (Fk c2 Lf)) (L2 J1 J2)); [|exact ER|reflexivity].
  intros i. destruct i as [|[|j|]|]; cbn [nthP Lo Ro];
    [exact Hc1|exact Hc2|rewrite !nthP_Lf; reflexivity|reflexivity|reflexivity].
Qed.

(** The generator's own value is typed. *)
Theorem genF1_typed : forall tm nm, O @ nm @r tp O ==> Sm (D_F1 tm) -> 'tagged[CtF1 tm, nm] : 'label[nm].
Proof.
  intros tm nm Hr. apply (infer_tag O _ _ (sty (CtF1 tm)) (D_F1 tm)); [apply (sg_typed O HS), CtF1_ok|exact Hr|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec (sty (CtF1 tm)) (sty (CtF1 tm))) as G.
  destruct (combination_eq_dec _ _); [exact G|contradiction].
Qed.
Theorem genF2_typed : forall tm nm, O @ nm @r tp O ==> Sm (D_F2 tm) -> 'tagged[CtF2 tm, nm] : 'label[nm].
Proof.
  intros tm nm Hr. apply (infer_tag O _ _ (sty (CtF2 tm)) (D_F2 tm)); [apply (sg_typed O HS), CtF2_ok|exact Hr|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec (sty (CtF2 tm)) (sty (CtF2 tm))) as G.
  destruct (combination_eq_dec _ _); [exact G|contradiction].
Qed.
End GenSound.

(** ** Type theorems, at any ontology with the generator's row *)
Lemma gEF1_at : forall tm J1, gEF1 tm (Pf J1) =
  match chkH (L1 J1) (extT4 tm (L1 J1)) with Fk a b => Sm (Pf (Fk a b)) | _ => Lf end.
Proof.
  intros tm J1. unfold gEF1, R3c, Pf. cbn [Ro].
  destruct (combination_eq_dec _ _) as [_|n0]; [|contradiction n0; reflexivity].
  destruct (chkH _ _); reflexivity.
Qed.
Lemma gEF2_at : forall tm J1 J2, gEF2 tm (Pf J1 '* Pf J2) =
  match chkH (L2 J1 J2) (extT4 tm (L2 J1 J2)) with Fk a b => Sm (Pf (Fk a b)) | _ => Lf end.
Proof.
  intros tm J1 J2. unfold gEF2, PU1, PU2, R3c, Pf. cbn [Lo Ro].
  destruct (combination_eq_dec _ _) as [_|n0]; [|contradiction n0; reflexivity].
  destruct (chkH _ _); reflexivity.
Qed.

Section GenTypes.
Variable O : Combination.

Theorem gF1_type : forall tm nm J1 J, O @ nm @r tp O ==> Sm (D_F1 tm) ->
  chkH (L1 J1) (extT4 tm (L1 J1)) = J -> isFk J = true -> tp O @ 'label[nm] @r Pf J1 ==> Sm (Pf J).
Proof.
  intros tm nm J1 J Hrow HR Hf. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geF1_ok tm nm (tp O) (Pf J1)) as E. rewrite gEF1_at, HR in E.
  destruct J; [discriminate|discriminate|exact E].
Qed.
Theorem gF1_refuses : forall tm nm J1, O @ nm @r tp O ==> Sm (D_F1 tm) ->
  isFk (chkH (L1 J1) (extT4 tm (L1 J1))) = false -> tp O @ 'label[nm] @r Pf J1 ==> Lf.
Proof.
  intros tm nm J1 Hrow Hf. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geF1_ok tm nm (tp O) (Pf J1)) as E. rewrite gEF1_at in E.
  destruct (chkH _ _); [exact E|exact E|discriminate].
Qed.
Theorem gF2_type : forall tm nm J1 J2 J, O @ nm @r tp O ==> Sm (D_F2 tm) ->
  chkH (L2 J1 J2) (extT4 tm (L2 J1 J2)) = J -> isFk J = true ->
  tp O @ 'label[nm] @r (Pf J1 '* Pf J2) ==> Sm (Pf J).
Proof.
  intros tm nm J1 J2 J Hrow HR Hf. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geF2_ok tm nm (tp O) (Pf J1 '* Pf J2)) as E. rewrite gEF2_at, HR in E.
  destruct J; [discriminate|discriminate|exact E].
Qed.
Theorem gF2_refuses : forall tm nm J1 J2, O @ nm @r tp O ==> Sm (D_F2 tm) ->
  isFk (chkH (L2 J1 J2) (extT4 tm (L2 J1 J2))) = false -> tp O @ 'label[nm] @r (Pf J1 '* Pf J2) ==> Lf.
Proof.
  intros tm nm J1 J2 Hrow Hf. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geF2_ok tm nm (tp O) (Pf J1 '* Pf J2)) as E. rewrite gEF2_at in E.
  destruct (chkH _ _); [exact E|exact E|discriminate].
Qed.
End GenTypes.

(** ** The generators: fresh names and rows *)
Definition symF_nm : Combination := Nat.iter 120 Sm Lf.
Definition trF_nm : Combination := Nat.iter 121 Sm Lf.
Definition preF_nm : Combination := Nat.iter 122 Sm Lf.
Definition indNF_nm : Combination := Nat.iter 123 Sm Lf.
Definition bcF_nm : Combination := Nat.iter 124 Sm Lf.
Definition andIF_nm : Combination := Nat.iter 125 Sm Lf.
Definition mpF_nm : Combination := Nat.iter 126 Sm Lf.

Definition D_symF := D_F1 tm_sym.
Definition D_trF := D_F2 tm_tr.
Definition D_preF := D_F2 tm_pre.
Definition D_indNF := D_F2 tm_indN.
Definition D_bcF := D_F2 tm_bc.
Definition D_andIF := D_F2 tm_andI.
Definition D_mpF := D_F2 tm_mp.

Section Generators.
Variable O : Combination.

Theorem symF_type : O @ symF_nm @r tp O ==> Sm D_symF -> forall s f g, validS s = true ->
  tp O @ 'label[symF_nm] @r Pf (EqJ s f g) ==> Sm (Pf (EqJ s g f)).
Proof. intros Hr s f g V. exact (gF1_type O _ _ _ _ Hr (T_sym s f g V) eq_refl). Qed.
Theorem trF_type : O @ trF_nm @r tp O ==> Sm D_trF -> forall s f g h, validS s = true ->
  tp O @ 'label[trF_nm] @r (Pf (EqJ s f g) '* Pf (EqJ s g h)) ==> Sm (Pf (EqJ s f h)).
Proof. intros Hr s f g h V. exact (gF2_type O _ _ _ _ _ Hr (T_tr s f g h V) eq_refl). Qed.
Theorem preF_type : O @ preF_nm @r tp O ==> Sm D_preF -> forall s f g s' M, validS s' = true ->
  tp O @ 'label[preF_nm] @r (Pf (EqJ s f g) '* Pf (TotJ s' M s)) ==> Sm (Pf (EqJ s' (comp f M) (comp g M))).
Proof. intros Hr s f g s' M V. exact (gF2_type O _ _ _ _ _ Hr (T_pre s f g s' M V) eq_refl). Qed.
Theorem indNF_type : O @ indNF_nm @r tp O ==> Sm D_indNF -> forall p f b h, validS p = true ->
  tp O @ 'label[indNF_nm] @r (Pf (EqJ p (comp f (at0 zero)) b) '* Pf (EqJ (Fk sN p) (comp f stepNm) (comp h (withI f))))
    ==> Sm (Pf (EqJ (Fk sN p) f (recN b h))).
Proof. intros Hr p f b h V. exact (gF2_type O _ _ _ _ _ Hr (T_indN p f b h V) eq_refl). Qed.
Theorem bcF_type : O @ bcF_nm @r tp O ==> Sm D_bcF -> forall p f G H, validS p = true ->
  tp O @ 'label[bcF_nm] @r (Pf (EqJ p (comp f (at0 tt)) G) '* Pf (EqJ p (comp f (at0 ff)) H))
    ==> Sm (Pf (EqJ (Fk sB p) f (bcase G H))).
Proof. intros Hr p f G H V. exact (gF2_type O _ _ _ _ _ Hr (T_bc p f G H V) eq_refl). Qed.
Theorem andIF_type : O @ andIF_nm @r tp O ==> Sm D_andIF -> forall s p q, validS s = true ->
  tp O @ 'label[andIF_nm] @r (Pf (ThmJ s p) '* Pf (ThmJ s q)) ==> Sm (Pf (ThmJ s (andP p q))).
Proof. intros Hr s p q V. exact (gF2_type O _ _ _ _ _ Hr (T_andI s p q V) eq_refl). Qed.
Theorem mpF_type : O @ mpF_nm @r tp O ==> Sm D_mpF -> forall s p q, validS s = true ->
  tp O @ 'label[mpF_nm] @r (Pf (ThmJ s p) '* Pf (ThmJ s (impP p q))) ==> Sm (Pf (ThmJ s q)).
Proof. intros Hr s p q V. exact (gF2_type O _ _ _ _ _ Hr (T_mp s p q V) eq_refl). Qed.

Theorem transF_mismatch : O @ trF_nm @r tp O ==> Sm D_trF -> forall s f g s2 g2 h,
  EqJ s2 g2 h <> EqJ s g h -> tp O @ 'label[trF_nm] @r (Pf (EqJ s f g) '* Pf (EqJ s2 g2 h)) ==> Lf.
Proof. intros Hr s f g s2 g2 h Hne. apply (gF2_refuses O _ _ _ _ Hr). rewrite T_tr_refused by exact Hne. reflexivity. Qed.
Theorem instanceF_refusal : O @ preF_nm @r tp O ==> Sm D_preF -> forall s f g s' M s2,
  s2 <> s -> tp O @ 'label[preF_nm] @r (Pf (EqJ s f g) '* Pf (TotJ s' M s2)) ==> Lf.
Proof. intros Hr s f g s' M s2 Hne. apply (gF2_refuses O _ _ _ _ Hr). rewrite T_pre_refused by exact Hne. reflexivity. Qed.
Theorem mpF_refusal : O @ mpF_nm @r tp O ==> Sm D_mpF -> forall s p s' p' q,
  (s', p') <> (s, p) -> tp O @ 'label[mpF_nm] @r (Pf (ThmJ s p) '* Pf (ThmJ s' (impP p' q))) ==> Lf.
Proof. intros Hr s p s' p' q Hne. apply (gF2_refuses O _ _ _ _ Hr). rewrite T_mp_refused by exact Hne. reflexivity. Qed.
Theorem andIF_refusal : O @ andIF_nm @r tp O ==> Sm D_andIF -> forall s p s' q,
  s' <> s -> tp O @ 'label[andIF_nm] @r (Pf (ThmJ s p) '* Pf (ThmJ s' q)) ==> Lf.
Proof. intros Hr s p s' q Hne. apply (gF2_refuses O _ _ _ _ Hr). rewrite T_andI_refused by exact Hne. reflexivity. Qed.
End Generators.

(** Every generator is sound, at any ontology that declares Pf and Sg. *)
Theorem generatorsF_sound : forall O, declares_Pf O -> declares_Sg O ->
  decl_sound O symF_nm D_symF /\ decl_sound O trF_nm D_trF /\ decl_sound O preF_nm D_preF /\
  decl_sound O indNF_nm D_indNF /\ decl_sound O bcF_nm D_bcF /\
  decl_sound O andIF_nm D_andIF /\ decl_sound O mpF_nm D_mpF.
Proof.
  intros O HP HS. repeat split; first [apply (gF1_decl_sound O HP HS)|apply (gF2_decl_sound O HP HS)].
Qed.

From Stdlib Require Import NArith.
Eval vm_compute in [r99.nsize gF1; r99.nsize gF2; r99.nsize (CtF2 tm_mp); r99.nsize (geF2 tm_mp); r99.nsize subF].

Definition r121_results := (chk_sub, subF_ok, gF1_eval, gF2_eval, gF1_ok, gF2_ok, CtF1_ok, CtF2_ok,
  gF1_decl_sound, gF2_decl_sound, genF1_typed, genF2_typed, gF1_type, gF2_type, gF1_refuses, gF2_refuses,
  (symF_type, trF_type, preF_type, indNF_type, bcF_type, andIF_type, mpF_type),
  (transF_mismatch, instanceF_refusal, mpF_refusal, andIF_refusal), generatorsF_sound).
Print Assumptions r121_results.
