(** * r67 (2026-12-04): list induction as a typed program over proof types.
    ind_prf takes a pair of proofs, of a base statement and a step statement.
    Its eliminator reads both statements from the names of the pair's
    component types, recovers the term f, the base G, the step H and the
    parameters ps from them, and checks, as the checker's rule 10 does, that
    they are the base and step of a list induction for f.  It then returns
    Proof[f = lrec G H (xs, ps)]; otherwise it refuses.  Its carrier builds
    the induction certificate from the two certificates. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r63 r64 r65 r66.
Open Scope string_scope.

Local Notation L := BigStep.functions.left_of.
Local Notation R := BigStep.functions.right_of.

Definition stp (U : Combination) : Combination := match U with Sm P => P | _ => Lf end.

(** ** From the quoted base and step statements: the quoted conclusion and the
    quoted parameters f, G, H, ps of the certificate. *)
Definition indS (r1 r2 : Combination) : option Combination :=
  let s1 := dqT r1 in let s2 := dqT r2 in
  let f := L (L (L (L s1))) in let G := L (L (R (L s1))) in let ps := R (L (R (L s1))) in
  let Lx := R (stp (R s1)) in let H := L (L (R (L s2))) in
  if indLTs ps then
    if combination_eq_dec (baseL f G ps Lx) s1 then
      if combination_eq_dec (stepL f H ps Lx) s2 then
        Some (Fk (qT (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (R s1))) (qT (Fk f (Fk G (Fk H ps)))))
      else None else None else None.

Local Opaque qP dqP get_l get_r equal chkLP get_par swn_prog trn_prog get_s indLP prsLP mapcpP.

Definition Lt (t : Term) : Term := Val get_l @@ t.
Definition Rt (t : Term) : Term := Val get_r @@ t.
Definition ft : Term := Lt (Lt (Lt (Lt (Ref "s1")))).
Definition Gt : Term := Lt (Lt (Rt (Lt (Ref "s1")))).
Definition pst : Term := Rt (Lt (Rt (Lt (Ref "s1")))).
Definition Lxt : Term := Rt (Val get_s @@ Rt (Ref "s1")).
Definition Ht : Term := Lt (Lt (Rt (Lt (Ref "s2")))).
Definition prs_t (i : nat) : Term := Val prsLP @@ fk (Val (tg i)) Lxt.
Definition baseLt : Term :=
  fk (fk (cpTt ft (fk (Val nilT) (prs_t 1))) (cpTt Gt pst)) (sm (fk (Val (Sm Lf)) Lxt)).
Definition stepLt : Term :=
  fk (fk (cpTt ft (fk (cpTt (Val consT) (fk P0t (fk (Val Pr1) (Val Lf)))) (prs_t 2)))
         (cpTt Ht (fk P0t (fk (Val Pr1) (fk (cpTt ft (fk (Val Pr1) (prs_t 2)))
                                             (Val mapcpP @@ fk pst (fk (Val Pr1) (prs_t 2))))))))
     (sm (fk (Val Lf) (fk (Val (Sm Lf)) Lxt))).
Definition conclt : Term :=
  fk (fk ft (cpTt (fk (fk Gt Ht) (fk (Val Lf) (Val Lf))) (fk P0t pst))) (Rt (Ref "s1")).
Definition prmt : Term := fk ft (fk Gt (fk Ht pst)).

Definition ind_prog : Combination := Eval cbv -[qP dqP get_l get_r get_s equal indLP prsLP mapcpP] in
  to_tree (star "r1" (star "r2"
  (star "s1" (star "s2"
     (Val indLP @@ fk (sm (Val Lf)) pst
        @@ (Val equal @@ baseLt @@ Ref "s1"
              @@ (Val equal @@ stepLt @@ Ref "s2"
                    @@ sm (fk (Val qP @@ conclt) (Val qP @@ prmt))
                    @@ Val Lf)
              @@ Val Lf)
        @@ Val Lf))
   @@ (Val dqP @@ Ref "r1") @@ (Val dqP @@ Ref "r2")))).

Lemma ind_ok : forall r1 r2, ind_prog @ r1 @r r2 ==> opt (indS r1 r2).
Proof.
  intros r1 r2. unfold indS. pose proof (dqP_ok r1) as D1. pose proof (dqP_ok r2) as D2.
  set (s1 := dqT r1) in *. set (s2 := dqT r2) in *. cbv zeta.
  set (f := L (L (L (L s1)))). set (G := L (L (R (L s1)))). set (ps := R (L (R (L s1)))).
  set (Lx := R (stp (R s1))). set (H := L (L (R (L s2)))).
  pose proof (equal_bt (baseL f G ps Lx) s1) as E1. destruct (appl_inv _ _ _ _ E1) as [w1 [E1a E1b]].
  pose proof (equal_bt (stepL f H ps Lx) s2) as E2. destruct (appl_inv _ _ _ _ E2) as [w2 [E2a E2b]].
  pose proof (indLP_ok ps) as I.
  pose proof (qP_ok (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (R s1))) as Q1.
  pose proof (qP_ok (Fk f (Fk G (Fk H ps)))) as Q2.
  pose proof (prsLP_ok Lx (tg 1)) as P1. pose proof (prsLP_ok Lx (tg 2)) as P2.
  pose proof (mapcpP_ok ps (Fk Pr1 (prsLt (tg 2) Lx))) as M.
  pose proof (get_s_spec (R s1)) as S0.
  destruct (indLTs ps); destruct (combination_eq_dec _ s1); destruct (combination_eq_dec _ s2);
  cbn [bt bT opt] in *;
  unfold ind_prog; evaluate2;
  repeat first [eassumption | apply get_l_spec | apply get_r_spec | progress evaluate2].
Qed.
Local Opaque ind_prog.

(** ** indS in terms of the statements *)
Lemma indS_spec : forall r1 r2 m, indS r1 r2 = Some m -> exists f G H ps Lx,
  dqT r1 = baseL f G ps Lx /\ dqT r2 = stepL f H ps Lx /\ indLTs ps = true /\
  m = Fk (qT (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (Sm (Fk (Sm Lf) Lx)))) (qT (Fk f (Fk G (Fk H ps)))).
Proof.
  intros r1 r2 m E. unfold indS in E. cbv zeta in E.
  destruct (indLTs _) eqn:Hi; [|discriminate].
  destruct (combination_eq_dec (baseL _ _ _ _) (dqT r1)) as [e1|]; [|discriminate].
  destruct (combination_eq_dec (stepL _ _ _ _) (dqT r2)) as [e2|]; [|discriminate].
  injection E as <-.
  set (Lx := R (stp (R (dqT r1)))) in *.
  assert (ER : R (dqT r1) = Sm (Fk (Sm Lf) Lx)) by (rewrite <- e1 at 1; reflexivity).
  rewrite ER. do 5 eexists. split; [symmetry; exact e1|]. split; [symmetry; exact e2|].
  split; [exact Hi|]. reflexivity.
Qed.

Lemma indS_hit : forall f G H ps Lx, indLTs ps = true ->
  indS (qT (baseL f G ps Lx)) (qT (stepL f H ps Lx)) =
  Some (Fk (qT (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (Sm (Fk (Sm Lf) Lx)))) (qT (Fk f (Fk G (Fk H ps))))).
Proof.
  intros f G H ps Lx Hi. unfold indS. rewrite !dqT_qT. cbv zeta.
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

Lemma chk_ind : forall C1 C2 f G H ps Lx,
  chkL C1 = Some (baseL f G ps Lx) -> chkL C2 = Some (stepL f H ps Lx) -> indLTs ps = true ->
  chkL (Fk (tg 10) (Fk (Fk C1 C2) (Fk f (Fk G (Fk H ps))))) =
  Some (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (Sm (Fk (Sm Lf) Lx))).
Proof.
  intros C1 C2 f G H ps Lx H1 H2 Hi. replace (tg 10) with (Sm (Sm (Sm (Sm (Sm (Sm (Sm (Sm (Sm (Sm Lf)))))))))) by reflexivity.
  cbn [chkL]. rewrite H1.
  unfold baseL at 1. rewrite H2, Hi. unfold ceqT. fold (baseL f G ps Lx).
  repeat match goal with |- context [combination_eq_dec ?a ?a] =>
    destruct (combination_eq_dec a a) as [_|n]; [|contradiction] end.
  reflexivity.
Qed.

(** ** The carrier *)
Definition Xind (x1 x2 q : Combination) : Combination := Fk (Fk (tg 10) (Fk (Fk (Fk (Fk x1 x2) Lf) q) Lf)) Lf.

Definition indc : Combination := Eval cbv -[ind_prog get_r get_l prf_nm] in to_tree (star "v"
  (star "p" (star "q"
     (''onStem1 (star "m" (BigStep.updates.tagger_t (fk (Val prf_nm) (Val get_l @@ Ref "m"))
          @@ fk (Val Lf) (fk (fk (Val (tg 10)) (fk (fk (fk (fk (Ref "p" @@ Val Lf) (Ref "q" @@ Val Lf)) (Val Lf)) (Val get_r @@ Ref "m")) (Val Lf))) (Val Lf))))
       @@ (Val ind_prog @@ R4 (Ref "p") @@ R4 (Ref "q"))))
   @@ (Val 'fst @@ Ref "v") @@ (Val 'snd @@ Ref "v"))).

Lemma indc_eval : forall x1 r1 x2 r2 nm q, indS r1 r2 = Some (Fk nm q) ->
  indc @ ('tagged['K1 x1, Fk prf_nm r1] '* 'tagged['K1 x2, Fk prf_nm r2]) ==> 'tagged['K1 (Xind x1 x2 q), Fk prf_nm nm].
Proof.
  intros x1 r1 x2 r2 nm q H.
  pose proof (fst_pair ('tagged['K1 x1, Fk prf_nm r1]) ('tagged['K1 x2, Fk prf_nm r2])) as F1.
  pose proof (snd_pair ('tagged['K1 x1, Fk prf_nm r1]) ('tagged['K1 x2, Fk prf_nm r2])) as F2.
  pose proof (ind_ok r1 r2) as T. rewrite H in T. cbn [opt] in T. destruct (appl_inv _ _ _ _ T) as [t0 [T1 T2]].
  pose proof (get_r_spec ('tagged['K1 x1, Fk prf_nm r1])) as G1; cbn [R] in G1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk prf_nm r1)])) as G2; cbn [R] in G2.
  pose proof (get_r_spec ('K1 (Fk prf_nm r1))) as G3; cbn [R] in G3.
  pose proof (get_r_spec (Fk prf_nm r1)) as G4; cbn [R] in G4.
  pose proof (get_r_spec ('tagged['K1 x2, Fk prf_nm r2])) as H1; cbn [R] in H1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk prf_nm r2)])) as H2; cbn [R] in H2.
  pose proof (get_r_spec ('K1 (Fk prf_nm r2))) as H3; cbn [R] in H3.
  pose proof (get_r_spec (Fk prf_nm r2)) as H4; cbn [R] in H4.
  pose proof (get_l_spec (Fk nm q)) as K1; cbn [L] in K1.
  pose proof (get_r_spec (Fk nm q)) as K2; cbn [R] in K2.
  unfold indc, Xind. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** The eliminator *)
Definition ind_elim : Combination := Eval cbv -[equal ind_prog get_r get_l get_s prf_nm] in to_tree
  (star "n" (star "a" (star "U"
    (star "r1" (star "r2" (star "t"
      (Val equal @@ Ref "U" @@ (BigStep.updates.lab (fk (Val prf_nm) (Ref "r1")) ''* BigStep.updates.lab (fk (Val prf_nm) (Ref "r2")))
         @@ (''onStem1 (star "m" (sm (BigStep.updates.lab (fk (Val prf_nm) (Val get_l @@ Ref "m"))))) @@ Ref "t")
         @@ Val Lf)))
     @@ XU1 @@ XU2 @@ (Val ind_prog @@ XU1 @@ XU2))))).

Definition indE (U : Combination) : Combination :=
  let r1 := R3c (PU1 U) in let r2 := R3c (PU2 U) in
  if combination_eq_dec U ('label[Fk prf_nm r1] '* 'label[Fk prf_nm r2])
  then match indS r1 r2 with Some m => Sm ('label[Fk prf_nm (L m)]) | None => Lf end
  else Lf.

Lemma ind_elim_ok : forall n a U, ind_elim @ n @r a @r U ==> indE U.
Proof.
  intros n a U. unfold indE, PU1, PU2, R3c.
  set (P := match L U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (L U)) as A2. fold P in A2.
  pose proof (get_r_spec P) as A3. pose proof (get_r_spec (R P)) as A4.
  pose proof (get_r_spec (R (R P))) as A5. pose proof (get_r_spec (R (R (R P)))) as A6.
  pose proof (get_r_spec (R (R (R (R P))))) as A7.
  pose proof (get_r_spec U) as B3. pose proof (get_r_spec (R U)) as B4.
  pose proof (get_r_spec (R (R U))) as B5. pose proof (get_r_spec (R (R (R U)))) as B6.
  pose proof (get_r_spec (R (R (R (R U))))) as B7.
  set (r1 := R (R (R (R (R P))))). set (r2 := R (R (R (R (R U))))).
  pose proof (ind_ok r1 r2) as T. destruct (appl_inv _ _ _ _ T) as [t0 [T1 T2]].
  pose proof (equal_bt U ('label[Fk prf_nm r1] '* 'label[Fk prf_nm r2])) as E.
  destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  destruct (combination_eq_dec _ _); cbn [bt] in E2;
  destruct (indS r1 r2) as [m|] eqn:Et; cbn [opt] in T2 |- *;
  [pose proof (get_l_spec m) as GL|..];
  unfold ind_elim; evaluate2; repeat first [eassumption | apply get_l_spec | progress cbn [opt] | progress evaluate2].
Qed.
Local Opaque ind_elim.

Definition ind_nm : Combination := Nat.iter 54 Sm Lf.
Definition D_ind : Combination := guard1 indc '* ind_elim.
Definition ind_prf : Combination := 'tagged[indc, ind_nm].

Lemma indc_concrete : concreteb indc = true.
Proof. vm_compute. reflexivity. Qed.

Section Ind.
Variable O : Combination.
Hypothesis HO : forall r D, O @ Fk prf_nm r @r tp O ==> Sm D -> D = D_prf r.
Hypothesis HA : forall r, O @ Fk prf_nm r @r tp O ==> Sm (D_prf r).
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Theorem ind_decl_sound : decl_sound O ind_nm D_ind.
Proof using HO HA.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec indc C)) as E.
  destruct (combination_eq_dec indc C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact indc_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (ind_elim_ok _ _ U)) as EU.
  unfold indE in EU. set (r1 := R3c (PU1 U)) in *. set (r2 := R3c (PU2 U)) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (indS r1 r2) as [m|] eqn:Et; [|discriminate]. injection EU as ->.
  rewrite HU in Hv. destruct (pair_type_inv O v _ _ Hv) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (proof_inv O HO v1 r1 Hv1) as [x1 [X1 [A [B [N [-> [Hx1 [Ec1 Er1]]]]]]]].
  destruct (proof_inv O HO v2 r2 Hv2) as [x2 [X2 [B2 [D [N2 [-> [Hx2 [Ec2 Er2]]]]]]]].
  destruct (indS_spec _ _ _ Et) as [f [G [H [ps [Lx [Eb [Es [Hi ->]]]]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (indc_eval x1 r1 x2 r2 _ _ Et)) as ->.
  cbn [L].
  rewrite <- Er1, Eb in Ec1. rewrite <- Er2, Es in Ec2.
  destruct (accepted_fork X1 _ Ec1) as [a1 [b1 [c1 ->]]].
  destruct (fork_value O x1 a1 b1 c1 Hx1) as [y1 [z1 [-> _]]].
  set (S' := Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (Sm (Fk (Sm Lf) Lx))).
  set (Q := qT (Fk f (Fk G (Fk H ps)))).
  set (X' := Xind (Fk (Fk a1 b1) c1) X2 Q).
  assert (Hg2 : pgF (qT S') ('K1 X') = 'K).
  { cbn [pgF]. unfold X', Xind, Q.
    replace (dqT (Fk (Fk (tg 10) (Fk (Fk (Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf) (qT (Fk f (Fk G (Fk H ps))))) Lf)) Lf))
      with (Fk (tg 10) (Fk (Fk (dqT (Fk (Fk a1 b1) c1)) (dqT X2)) (Fk f (Fk G (Fk H ps)))))
      by (cbn [dqT tg Nat.iter]; rewrite dqT_qT; reflexivity).
    rewrite (chk_ind _ _ _ _ _ _ _ Ec1 Ec2 Hi). cbn [optS]. rewrite dqT_qT. fold S'.
    destruct (combination_eq_dec _ _) as [|n]; [reflexivity|contradiction]. }
  apply (infer_tag O _ _ ('K1 X') (D_prf (qT S'))); [ |apply HA|].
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
    pose proof (prf_guard_ok (qT S') ('K1 X')) as G'. rewrite Hg2 in G'. exact G'.
Qed.
End Ind.

(** ** An ontology with the family, sym, trans and ind *)
Definition rows_ind : list (Combination * Combination) := [(sym_nm, D_sym); (trans_nm, D_trans); (ind_nm, D_ind)].
Definition O_ind : Combination := alt prf_entry (rows rows_ind).

Lemma O_ind_prf : forall r, O_ind @ Fk prf_nm r @r tp O_ind ==> Sm (D_prf r).
Proof.
  intros r; unfold O_ind; apply alt_some; [apply prf_entry_hit|].
  pose proof (rows_spec rows_ind (Fk prf_nm r) Lf) as Rr.
  destruct (appl_inv _ _ _ _ Rr) as [p [Hp _]]. eexists; exact Hp.
Qed.

Lemma O_ind_row : forall n D, lookup rows_ind n = Some D -> O_ind @ n @r tp O_ind ==> Sm D.
Proof.
  intros n D H. unfold O_ind; apply alt_none.
  - apply prf_entry_miss. unfold rows_ind in H; cbn [lookup] in H.
    destruct (combination_eq_dec sym_nm n) as [<-|]; [reflexivity|].
    destruct (combination_eq_dec trans_nm n) as [<-|]; [reflexivity|].
    destruct (combination_eq_dec ind_nm n) as [<-|]; [reflexivity|discriminate].
  - pose proof (rows_spec rows_ind n (tp O_ind)) as Rr. rewrite H in Rr. exact Rr.
Qed.

Lemma O_ind_inv : forall n D, O_ind @ n @r tp O_ind ==> Sm D ->
  (exists r, n = Fk prf_nm r /\ D = D_prf r) \/ (n = sym_nm /\ D = D_sym) \/ (n = trans_nm /\ D = D_trans)
  \/ (n = ind_nm /\ D = D_ind).
Proof.
  intros n D H; unfold O_ind in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - inversion E; subst; left; eapply prf_entry_inv; exact H1.
  - right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E. unfold rows_ind in E; cbn [lookup] in E.
    destruct (combination_eq_dec sym_nm n) as [<-|]; cbn [opt] in E; [inversion E; auto|].
    destruct (combination_eq_dec trans_nm n) as [<-|]; cbn [opt] in E; [inversion E; auto|].
    destruct (combination_eq_dec ind_nm n) as [<-|]; cbn [opt] in E; [inversion E; auto|discriminate].
Qed.

Lemma O_ind_HO : forall r D, O_ind @ Fk prf_nm r @r tp O_ind ==> Sm D -> D = D_prf r.
Proof.
  intros r D H. destruct (O_ind_inv _ _ H) as [[r' [E ->]]|[[E _]|[[E _]|[E _]]]];
    [injection E as <-; reflexivity|discriminate..].
Qed.

Theorem O_ind_sound : ontology_sound O_ind.
Proof.
  intros n D H. destruct (O_ind_inv n D H) as [[r [-> ->]]|[[-> ->]|[[-> ->]|[-> ->]]]].
  - apply prf_decl_sound.
  - apply sym_decl_sound; [exact O_ind_HO|exact O_ind_prf].
  - apply trans_decl_sound; [exact O_ind_HO|exact O_ind_prf].
  - apply ind_decl_sound; [exact O_ind_HO|exact O_ind_prf].
Qed.
Print Assumptions O_ind_sound.

Lemma O_ind_ind : O_ind @ ind_nm @r tp O_ind ==> Sm D_ind.
Proof.
  apply O_ind_row. unfold rows_ind; cbn [lookup].
  destruct (combination_eq_dec sym_nm ind_nm); [discriminate|].
  destruct (combination_eq_dec trans_nm ind_nm); [discriminate|].
  destruct (combination_eq_dec ind_nm ind_nm); [reflexivity|contradiction].
Qed.

(** ** The type of ind: from proofs of the base and step of a list induction for f,
    a proof that f is the list recursion with that base and step. *)
Theorem ind_type : forall f G H ps Lx, indLTs ps = true ->
  tp O_ind @ 'label[ind_nm] @r (Proof (baseL f G ps Lx) '* Proof (stepL f H ps Lx))
    ==> Sm (Proof (Fk (Fk f (cpT (lrecT G H) (Fk P0 ps))) (Sm (Fk (Sm Lf) Lx)))).
Proof.
  intros f G H ps Lx Hi. eapply tp_abs; [exact O_ind_ind|]. apply elim_of_fwd.
  pose proof (ind_elim_ok ind_nm (tp O_ind) (Proof (baseL f G ps Lx) '* Proof (stepL f H ps Lx))) as E.
  unfold indE, PU1, PU2, R3c, Proof, prf_name in E. cbn [L R] in E.
  destruct (combination_eq_dec _ _) as [_|n]; [|contradiction].
  rewrite (indS_hit f G H ps Lx Hi) in E. exact E.
Qed.
Print Assumptions ind_type.

(** A base or step statement whose parameters do not form a list induction is refused:
    two copies of the proof of rev (rev xs) = xs. *)
Theorem ind_mismatch :
  tp O_ind @ 'label[ind_nm] @r (Proof S_revrev '* Proof S_revrev) ==> Lf.
Proof.
  eapply tp_abs; [exact O_ind_ind|]. apply elim_of_fwd.
  pose proof (ind_elim_ok ind_nm (tp O_ind) (Proof S_revrev '* Proof S_revrev)) as E.
  replace (indE (Proof S_revrev '* Proof S_revrev)) with Lf in E by (vm_compute; reflexivity). exact E.
Qed.

(** ** An example: the list induction inside the search's certificate for xs ++ [] = xs. *)
Fixpoint findInd (c : Combination) : option Combination :=
  match c with
  | Fk t P => if combination_eq_dec t (tg 10) then Some c else
     match findInd t with Some x => Some x | None => findInd P end
  | _ => None end.
Definition c_ind : Combination := Eval vm_compute in match findInd s_appnil with Some c => c | None => Lf end.
Definition cb : Combination := Eval vm_compute in match c_ind with Fk _ (Fk (Fk a _) _) => a | _ => Lf end.
Definition cs : Combination := Eval vm_compute in match c_ind with Fk _ (Fk (Fk _ b) _) => b | _ => Lf end.
Definition prm : Combination := Eval vm_compute in match c_ind with Fk _ (Fk _ p) => p | _ => Lf end.

(** The parameters: f = app2 P0 nilT, the base G = f[nil] (that is, [] ++ []), the step
    H = cons2 P0 Pr2, and no further parameters. *)
Definition f_an : Combination := app2 P0 nilT.
Definition G_an : Combination := cpT f_an (Fk nilT Lf).
Definition H_an : Combination := cons2 P0 Pr2.
Lemma prm_an : prm = Fk f_an (Fk G_an (Fk H_an Lf)).
Proof. vm_compute. reflexivity. Qed.

Definition Sb : Combination := baseL f_an G_an Lf Lf.
Definition Ss : Combination := stepL f_an H_an Lf Lf.
Lemma cb_ok : chkL cb = Some Sb. Proof. vm_compute. reflexivity. Qed.
Lemma cs_ok : chkL cs = Some Ss. Proof. vm_compute. reflexivity. Qed.

Definition p_b : Combination := 'tagged['K1 (qT cb), prf_name Sb].
Definition p_s : Combination := 'tagged['K1 (qT cs), prf_name Ss].
Definition S_ind : Combination := Fk (Fk f_an (cpT (lrecT G_an H_an) (Fk P0 Lf))) sL.

Lemma prf_typed_ind : forall c S, chkL c = Some S ->
  infer O_ind @ 'tagged['K1 (qT c), prf_name S] ==> Sm (Proof S).
Proof.
  intros c S Hc.
  apply (infer_tag O_ind ('K1 (qT c)) (prf_name S) ('K1 (qT c)) (D_prf (qT S))).
  - apply concrete_is_self_typed. cbn [concreteb label_pair negb andb]. apply qT_concrete.
  - apply O_ind_prf.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prf_guard_ok (qT S) ('K1 (qT c))) as G.
    replace (pgF (qT S) ('K1 (qT c))) with 'K in G; [exact G|].
    cbn [pgF]. rewrite dqT_qT, Hc. destruct (chkL_sound_n (csz c) c (le_n _)) as [K _].
    destruct (K S Hc) as [A [B [N [-> _]]]]. cbn [optS]. rewrite dqT_qT.
    destruct (combination_eq_dec _ _) as [|n]; [reflexivity|contradiction].
Qed.

Lemma ind_typed : infer O_ind @ ind_prf ==> Sm ('label[ind_nm]).
Proof.
  apply (infer_tag O_ind indc ind_nm indc D_ind); [apply concrete_is_self_typed, indc_concrete|exact O_ind_ind|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec indc indc) as G. destruct (combination_eq_dec indc indc); [exact G|contradiction].
Qed.

(** ind (p_b, p_s) : Proof[xs ++ [] = lrec G H xs], from the proofs of the base and the step. *)
Theorem ind_app_nil : exists w,
  ind_prf @ (p_b '* p_s) ==> w /\ infer O_ind @ w ==> Sm (Proof S_ind).
Proof.
  assert (Hi : indLTs Lf = true) by reflexivity.
  pose proof (indS_hit f_an G_an H_an Lf Lf Hi) as Et.
  assert (E : ind_prf @ (p_b '* p_s) ==> 'tagged['K1 (Xind (qT cb) (qT cs) (qT (Fk f_an (Fk G_an (Fk H_an Lf))))),
      Fk prf_nm (qT (Fk (Fk f_an (cpT (lrecT G_an H_an) (Fk P0 Lf))) (Sm (Fk (Sm Lf) Lf))))])
    by (unfold ind_prf, p_b, p_s, prf_name; apply tagged_eval, indc_eval; exact Et).
  eexists. split; [exact E|].
  eapply (tp_sound O_ind O_ind_sound);
    [apply ind_typed|apply pair_typed; apply prf_typed_ind; [exact cb_ok|exact cs_ok]| |exact E].
  unfold S_ind, Sb, Ss. replace sL with (Sm (Fk (Sm Lf) Lf)) by reflexivity.
  apply (ind_type f_an G_an H_an Lf Lf Hi).
Qed.
Print Assumptions ind_app_nil.
