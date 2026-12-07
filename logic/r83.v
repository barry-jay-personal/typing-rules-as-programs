(** * r83 (2026-12-04): two typed rules of proof on the theorems of r82.
      andI : Thm2 * Thm2 -> Thm2     from theorems of p and q, a theorem of and2 p q
      mp   : Thm2 * Thm2 -> Thm2     from theorems of p and imp2 p q, a theorem of q
    A value of Thm2 is tagged[K1 (qT (Fk p sg) '* X), thm2_nm], where X quotes
    a certificate of p = tt at sg.  Each rule reads the propositions and the
    certificates of its two arguments, builds the new proposition and the new
    certificate, and then runs r82's guard program thmchk on the result: when
    thmchk accepts, the result is tagged with thm2_nm; when it refuses (for
    example when the two signatures differ) the rule applies cdither, which
    has no value.  So whatever a rule returns is a value of Thm2, and the
    declared type Thm2 * Thm2 -> Thm2 is sound by construction (as r70's
    transitivity).  On theorems at one signature the rules always return. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans divergence.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r65 r73 r74 r75 r76 r77 r82.
Open Scope string_scope.

Local Opaque equal chkBP dqP qP soBP sigOfBP get_par propchk thmchk cdither.

(** ** The certificates *)
(** and2 p q = tt at sg: congruence in the tuple rewrites and2 p q to and2 tt tt,
    the boolean law gives and2 tt tt = cpT P0 [tt], and the projection law gives tt. *)
Definition cAnd (sg C1 C2 : Combination) : Combination :=
  Fk (tg 3) (Fk (Fk (tg 3) (Fk (Fk (tg 4) (Fk andR (Fk (Fk C1 (Fk C2 Lf)) sg)))
                               (Fk (tg 2) (Fk (and2 ttT ttT) sg))))
                (Fk (tg 2) (Fk (cpT P0 (Fk ttT Lf)) sg))).
(** q = tt at sg: congruence rewrites imp2 p q to imp2 tt q, the boolean law gives
    cpT P0 [q], the projection law gives q; symmetry, then transitivity with
    imp2 p q = tt. *)
Definition cMp (q sg C1 C2 : Combination) : Combination :=
  Fk (tg 3) (Fk (Fk (tg 1) (Fk (tg 3) (Fk (Fk (tg 3) (Fk (Fk (tg 4) (Fk impR' (Fk (Fk C1 (Fk (Fk Lf (Fk q sg)) Lf)) sg)))
                                                      (Fk (tg 2) (Fk (imp2 ttT q) sg))))
                                         (Fk (tg 2) (Fk (cpT P0 (Fk q Lf)) sg)))))
                C2).

Lemma ceqT_refl : forall a, ceqT a a = true.
Proof. intros a; unfold ceqT; destruct (combination_eq_dec a a); congruence. Qed.

Lemma chkB_trans : forall X Y A B D N, chkB X = Some (Fk (Fk A B) N) -> chkB Y = Some (Fk (Fk B D) N) ->
  chkB (Fk (tg 3) (Fk X Y)) = Some (Fk (Fk A D) N).
Proof. intros X Y A B D N H1 H2. change (tg 3) with (Sm (Sm (Sm Lf))). cbn [chkB]. rewrite H1, H2, ceqT_refl. reflexivity. Qed.
Lemma chkB_sym : forall X A B N, chkB X = Some (Fk (Fk A B) N) -> chkB (Fk (tg 1) X) = Some (Fk (Fk B A) N).
Proof. intros X A B N H. change (tg 1) with (Sm Lf). cbn [chkB]. rewrite H. reflexivity. Qed.
Lemma chkB_law : forall A B N, lawLB A = Some B -> chkB (Fk (tg 2) (Fk A N)) = Some (Fk (Fk A B) N).
Proof. intros A B N H. change (tg 2) with (Sm (Sm Lf)). cbn [chkB]. rewrite H. reflexivity. Qed.
Lemma chkB_refl : forall A N, chkB (Fk Lf (Fk A N)) = Some (Fk (Fk A A) N).
Proof. reflexivity. Qed.
Lemma chkB_cong2 : forall H X Y a a' b b' N, chkB X = Some (Fk (Fk a a') N) -> chkB Y = Some (Fk (Fk b b') N) ->
  chkB (Fk (tg 4) (Fk H (Fk (Fk X (Fk Y Lf)) N))) = Some (Fk (Fk (cpT H (Fk a (Fk b Lf))) (cpT H (Fk a' (Fk b' Lf)))) N).
Proof. intros H X Y a a' b b' N H1 H2. change (tg 4) with (Sm (Sm (Sm (Sm Lf)))). cbn [chkB chksB]. rewrite H1, H2, !ceqT_refl. reflexivity. Qed.

Lemma law_and_tt : lawLB (and2 ttT ttT) = Some (cpT P0 (Fk ttT Lf)). Proof. vm_compute. reflexivity. Qed.
Lemma law_proj_tt : lawLB (cpT P0 (Fk ttT Lf)) = Some ttT. Proof. vm_compute. reflexivity. Qed.
Lemma law_imp_tt : forall q, lawLB (imp2 ttT q) = Some (cpT P0 (Fk q Lf)). Proof. intros q. reflexivity. Qed.
Lemma law_proj : forall q, lawLB (cpT P0 (Fk q Lf)) = Some q. Proof. intros q. reflexivity. Qed.

Theorem cAnd_ok : forall p q sg C1 C2, chkB C1 = Some (Fk (Fk p ttT) sg) -> chkB C2 = Some (Fk (Fk q ttT) sg) ->
  chkB (cAnd sg C1 C2) = Some (Fk (Fk (and2 p q) ttT) sg).
Proof.
  intros p q sg C1 C2 H1 H2. unfold cAnd.
  eapply chkB_trans; [eapply chkB_trans; [exact (chkB_cong2 andR _ _ _ _ _ _ _ H1 H2)|apply chkB_law, law_and_tt]
                     |apply chkB_law, law_proj_tt].
Qed.

Theorem cMp_ok : forall p q sg C1 C2, chkB C1 = Some (Fk (Fk p ttT) sg) -> chkB C2 = Some (Fk (Fk (imp2 p q) ttT) sg) ->
  chkB (cMp q sg C1 C2) = Some (Fk (Fk q ttT) sg).
Proof.
  intros p q sg C1 C2 H1 H2. unfold cMp.
  eapply chkB_trans; [|exact H2]. apply chkB_sym.
  eapply chkB_trans; [eapply chkB_trans; [exact (chkB_cong2 impR' _ _ _ _ _ _ _ H1 (chkB_refl q sg))|apply chkB_law, law_imp_tt]
                     |apply chkB_law, law_proj].
Qed.

Lemma soB_and : forall sg p q, soB (sigOfB sg) p = Some SB -> soB (sigOfB sg) q = Some SB ->
  soB (sigOfB sg) (and2 p q) = Some SB.
Proof. intros sg p q Hp Hq. unfold and2, cpT. cbn [soB soBs]. rewrite Hp, Hq. reflexivity. Qed.
Lemma soB_imp : forall sg p q, soB (sigOfB sg) (imp2 p q) = Some SB -> soB (sigOfB sg) q = Some SB.
Proof.
  intros sg p q H. unfold imp2, cpT in H. cbn [soB soBs] in H.
  destruct (soB (sigOfB sg) p); [|discriminate].
  destruct (soB (sigOfB sg) q) as [[| |]|]; cbn in H; try discriminate; destruct s; try discriminate; reflexivity.
Qed.

(** ** The output stage, shared by both rules.
    On a candidate carrier P = Q '* X, sel2 runs thmchk and gives I when it
    accepts, cdither when it refuses; mkT2 tags K1 P with thm2_nm.  thmchk is
    not concrete (it holds chkBP), so the carrier holds it quoted, as qthm,
    and unquotes it at run time, made to depend on P. *)
Definition qthm : Combination := qT thmchk.
Definition sel2 : Combination := Eval cbv -[dqP qthm cdither] in to_tree (star "P"
  ((Val dqP @@ (Val ('K1 qthm) @@ Ref "P")) @@ Ref "P" @@ Val 'I @@ Val cdither)).
Local Opaque qthm.
Definition mkT2 : Combination := Eval cbv -[thm2_nm] in to_tree (star "P"
  (BigStep.updates.tagger_t (Val thm2_nm) @@ fk (Val Lf) (Ref "P"))).
Definition out2 : Combination := 'S2[sel2, mkT2].

Lemma sel2_ok : forall P, sel2 @ P ==> if thmOK P then 'I else cdither.
Proof.
  intros P. pose proof (thmchk_ok P) as K. pose proof (dqP_ok (qT thmchk)) as Q. rewrite dqT_qT in Q.
  change (qT thmchk) with qthm in Q.
  assert (K1q : ('K1 qthm) @ P ==> qthm) by evaluate.
  destruct (thmOK P); cbn [bt] in K; unfold sel2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Lemma mkT2_ok : forall P, mkT2 @ P ==> 'tagged['K1 P, thm2_nm].
Proof. intros P. unfold mkT2. evaluate2; repeat first [eassumption | progress evaluate2]. Qed.

Local Opaque sel2 mkT2.

Lemma out2_inv : forall P w, out2 @ P ==> w -> thmOK P = true /\ w = 'tagged['K1 P, thm2_nm].
Proof.
  intros P w H. destruct (eval_evaln _ _ H) as [k Hk].
  destruct (evaln_S2_inv _ _ _ _ _ Hk) as [j [a [b [_ [Ha [Hb Hw]]]]]].
  pose proof (eval_deterministic _ _ (evaln_eval _ _ _ Ha) _ (sel2_ok P)) as ->.
  pose proof (eval_deterministic _ _ (evaln_eval _ _ _ Hb) _ (mkT2_ok P)) as ->.
  apply evaln_eval in Hw.
  destruct (thmOK P);
    [split; [reflexivity|exact (eval_deterministic _ _ Hw _ (I_eval _))]
    |exfalso; exact (cdither_no_value _ _ Hw)].
Qed.

Lemma out2_ok : forall P, thmOK P = true -> out2 @ P ==> 'tagged['K1 P, thm2_nm].
Proof.
  intros P HP. pose proof (sel2_ok P) as S. rewrite HP in S. pose proof (mkT2_ok P) as M.
  unfold out2. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Local Opaque out2.

(** A rule's carrier: mk builds the candidate, out2 checks and tags it. *)
Definition ruleC (mk : Combination) : Combination := 'S2['K1 out2, mk].

Lemma ruleC_inv : forall mk k v w, evaln k (ruleC mk @ v) w ->
  exists P, mk @ v ==> P /\ thmOK P = true /\ w = 'tagged['K1 P, thm2_nm].
Proof.
  intros mk k v w H. destruct (evaln_S2_inv _ _ _ _ _ H) as [j [a [b [_ [Ha [Hb Hw]]]]]].
  pose proof (eval_deterministic _ _ (evaln_eval _ _ _ Ha) _ (eval_k out2 v)) as ->.
  exists b. split; [exact (evaln_eval _ _ _ Hb)|]. exact (out2_inv _ _ (evaln_eval _ _ _ Hw)).
Qed.

Lemma ruleC_ok : forall mk v P, mk @ v ==> P -> thmOK P = true -> ruleC mk @ v ==> 'tagged['K1 P, thm2_nm].
Proof.
  intros mk v P H HP. pose proof (out2_ok P HP) as K. unfold ruleC. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** The candidates.  The argument is a pair of theorems
    tagged[K1 (Q1 '* X1), n1] '* tagged[K1 (Q2 '* X2), n2]:
    (fst v) Lf is Q1 '* X1, whose fst is Q1 and snd is X1. *)
Definition Q1t : Term := Val dqP @@ (Val 'fst @@ (Val 'fst @@ Ref "v" @@ Val Lf)).
Definition X1t : Term := Val dqP @@ (Val 'snd @@ (Val 'fst @@ Ref "v" @@ Val Lf)).
Definition Q2t : Term := Val dqP @@ (Val 'fst @@ (Val 'snd @@ Ref "v" @@ Val Lf)).
Definition X2t : Term := Val dqP @@ (Val 'snd @@ (Val 'snd @@ Ref "v" @@ Val Lf)).

(** andR and impR' are not concrete (they hold the label shape Fk P0 (Fk Lf _)),
    so the programs hold them quoted, as andq and impq, and unquote them at run
    time, made to depend on the argument v (andt, impt). *)
Definition andq : Combination := qT andR.
Definition andt : Term := Val dqP @@ (Val ('K1 andq) @@ Ref "v").
Definition cAndt (sg C1 C2 : Term) : Term :=
  fk (Val (tg 3)) (fk (fk (Val (tg 3)) (fk (fk (Val (tg 4)) (fk andt (fk (fk C1 (fk C2 (Val Lf))) sg)))
                                          (fk (Val (tg 2)) (fk (fk (fk andt (fk (Val ttT) (fk (Val ttT) (Val Lf)))) (Val Lf)) sg))))
                     (fk (Val (tg 2)) (fk (Val (cpT P0 (Fk ttT Lf))) sg))).
Definition impq : Combination := qT impR'.
Definition impt : Term := Val dqP @@ (Val ('K1 impq) @@ Ref "v").
Definition cMpt (q sg C1 C2 : Term) : Term :=
  fk (Val (tg 3)) (fk (fk (Val (tg 1)) (fk (Val (tg 3)) (fk (fk (Val (tg 3))
        (fk (fk (Val (tg 4)) (fk impt (fk (fk C1 (fk (fk (Val Lf) (fk q sg)) (Val Lf))) sg)))
            (fk (Val (tg 2)) (fk (fk (fk impt (fk (Val ttT) (fk q (Val Lf)))) (Val Lf)) sg))))
        (fk (Val (tg 2)) (fk (fk (fk (Val P0) (fk q (Val Lf))) (Val Lf)) sg)))))
     C2).

(** andI: (p, sg) from Q1, q from Q2; the candidate is
    qT (Fk (and2 p q) sg) '* qT (cAnd sg C1 C2). *)
Definition mkA : Combination := Eval cbv -[dqP qP andq] in to_tree (star "v"
  (case3 Q1t (Val Lf) "u" (Val Lf) "p" "sg"
    (case3 Q2t (Val Lf) "u" (Val Lf) "q" "sg2"
      ((Val qP @@ fk (fk (fk andt (fk (Ref "p") (fk (Ref "q") (Val Lf)))) (Val Lf)) (Ref "sg"))
       ''* (Val qP @@ cAndt (Ref "sg") X1t X2t))))).

(** mp: sg from Q1; q from Q2 = Fk (Fk (Fk h (Fk p' (Fk q z))) e2) sg2; the
    candidate is qT (Fk q sg) '* qT (cMp q sg C1 C2). *)
Definition mkM : Combination := Eval cbv -[dqP qP impq] in to_tree (star "v"
  (case3 Q2t (Val Lf) "u" (Val Lf) "e" "sg2"
    (case3 (Ref "e") (Val Lf) "u" (Val Lf) "e1" "e2"
      (case3 (Ref "e1") (Val Lf) "u" (Val Lf) "h" "T"
        (case3 (Ref "T") (Val Lf) "u" (Val Lf) "p1" "R"
          (case3 (Ref "R") (Val Lf) "u" (Val Lf) "q" "z"
            (case3 Q1t (Val Lf) "u" (Val Lf) "p" "sg"
              ((Val qP @@ fk (Ref "q") (Ref "sg")) ''* (Val qP @@ cMpt (Ref "q") (Ref "sg") X1t X2t))))))))).

Local Opaque andq impq.

Definition thmv (Q X n : Combination) : Combination := 'tagged['K1 (Q '* X), n].

Ltac pairs v1 v2 :=
  pose proof (fst_pair v1 v2); pose proof (snd_pair v1 v2).

Lemma mkA_ok : forall p sg x1 n1 q sg2 x2 n2,
  mkA @ (thmv (qT (Fk p sg)) (qT x1) n1 '* thmv (qT (Fk q sg2)) (qT x2) n2)
    ==> (qT (Fk (and2 p q) sg) '* qT (cAnd sg x1 x2)).
Proof.
  intros p sg x1 n1 q sg2 x2 n2. unfold thmv.
  pairs ('tagged['K1 (qT (Fk p sg) '* qT x1), n1]) ('tagged['K1 (qT (Fk q sg2) '* qT x2), n2]).
  assert (E1 : 'tagged['K1 (qT (Fk p sg) '* qT x1), n1] @ Lf ==> (qT (Fk p sg) '* qT x1)) by (apply tagged_eval; evaluate).
  assert (E2 : 'tagged['K1 (qT (Fk q sg2) '* qT x2), n2] @ Lf ==> (qT (Fk q sg2) '* qT x2)) by (apply tagged_eval; evaluate).
  pairs (qT (Fk p sg)) (qT x1). pairs (qT (Fk q sg2)) (qT x2).
  pose proof (dqP_ok (qT (Fk p sg))) as D1. pose proof (dqP_ok (qT (Fk q sg2))) as D2.
  pose proof (dqP_ok (qT x1)) as D3. pose proof (dqP_ok (qT x2)) as D4.
  rewrite dqT_qT in D1, D2, D3, D4.
  pose proof (qP_ok (Fk (and2 p q) sg)) as P1. pose proof (qP_ok (cAnd sg x1 x2)) as P2.
  assert (I1 : ('K1 andq) @ ('tagged['K1 (qT (Fk p sg) '* qT x1), n1] '* 'tagged['K1 (qT (Fk q sg2) '* qT x2), n2]) ==> andq)
    by evaluate.
  pose proof (dqP_ok (qT andR)) as I2. rewrite dqT_qT in I2. change (qT andR) with andq in I2.
  unfold and2, cpT, cAnd in P1, P2 |- *.
  unfold mkA. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Lemma mkM_ok : forall p sg x1 n1 p' q sg2 x2 n2,
  mkM @ (thmv (qT (Fk p sg)) (qT x1) n1 '* thmv (qT (Fk (imp2 p' q) sg2)) (qT x2) n2)
    ==> (qT (Fk q sg) '* qT (cMp q sg x1 x2)).
Proof.
  intros p sg x1 n1 p' q sg2 x2 n2. unfold thmv.
  pairs ('tagged['K1 (qT (Fk p sg) '* qT x1), n1]) ('tagged['K1 (qT (Fk (imp2 p' q) sg2) '* qT x2), n2]).
  assert (E1 : 'tagged['K1 (qT (Fk p sg) '* qT x1), n1] @ Lf ==> (qT (Fk p sg) '* qT x1)) by (apply tagged_eval; evaluate).
  assert (E2 : 'tagged['K1 (qT (Fk (imp2 p' q) sg2) '* qT x2), n2] @ Lf ==> (qT (Fk (imp2 p' q) sg2) '* qT x2))
    by (apply tagged_eval; evaluate).
  pairs (qT (Fk p sg)) (qT x1). pairs (qT (Fk (imp2 p' q) sg2)) (qT x2).
  pose proof (dqP_ok (qT (Fk p sg))) as D1. pose proof (dqP_ok (qT (Fk (imp2 p' q) sg2))) as D2.
  pose proof (dqP_ok (qT x1)) as D3. pose proof (dqP_ok (qT x2)) as D4.
  rewrite dqT_qT in D1, D2, D3, D4.
  pose proof (qP_ok (Fk q sg)) as P1. pose proof (qP_ok (cMp q sg x1 x2)) as P2.
  assert (I1 : ('K1 impq) @ (thmv (qT (Fk p sg)) (qT x1) n1 '* thmv (qT (Fk (imp2 p' q) sg2)) (qT x2) n2) ==> impq)
    by evaluate.
  pose proof (dqP_ok (qT impR')) as I2. rewrite dqT_qT in I2. change (qT impR') with impq in I2. unfold thmv in I1.
  unfold imp2, cpT, cMp in P2, D2 |- *.
  unfold mkM. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Local Opaque mkA mkM.

(** ** The rules *)
Definition andI_nm : Combination := Nat.iter 73 Sm Lf.
Definition mp_nm : Combination := Nat.iter 74 Sm Lf.
Definition andc : Combination := ruleC mkA.
Definition mpc : Combination := ruleC mkM.
Definition andI : Combination := 'tagged[andc, andI_nm].
Definition mp : Combination := 'tagged[mpc, mp_nm].

(** One eliminator for both: Thm2 * Thm2 to Thm2; any other argument type is refused. *)
Definition pair_elim : Combination := Eval cbv -[equal Thm2] in to_tree
  (star "n" (star "a" (star "U" (Val equal @@ Ref "U" @@ Val (Thm2 '* Thm2) @@ Val (Sm Thm2) @@ Val Lf)))).

Lemma pair_elim_ok : forall n a U,
  pair_elim @ n @r a @r U ==> (if combination_eq_dec U (Thm2 '* Thm2) then Sm Thm2 else Lf).
Proof.
  intros n a U. pose proof (equal_bt U (Thm2 '* Thm2)) as E. destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  destruct (combination_eq_dec U (Thm2 '* Thm2)); cbn [bt] in E2;
  unfold pair_elim; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Definition D_andI : Combination := guard1 andc '* pair_elim.
Definition D_mp : Combination := guard1 mpc '* pair_elim.

Lemma andc_concrete : concreteb andc = true. Proof. vm_compute. reflexivity. Qed.
Lemma mpc_concrete : concreteb mpc = true. Proof. vm_compute. reflexivity. Qed.

(** ** Theorems at any ontology that declares Thm2 by D_thm2 (and PropT by D_prop) *)
Section Gen.
Variable O : Combination.
Hypothesis HOt : forall D, O @ thm2_nm @r tp O ==> Sm D -> D = D_thm2.
Hypothesis HAt : O @ thm2_nm @r tp O ==> Sm D_thm2.
Hypothesis HAp : O @ propq_nm @r tp O ==> Sm D_prop.

Lemma thm2v_typed_O : forall p sg x, soB (sigOfB sg) p = Some SB -> chkB x = Some (Fk (Fk p ttT) sg) ->
  infer O @ 'tagged['K1 (qT (Fk p sg) '* qT x), thm2_nm] ==> Sm Thm2.
Proof using HAt.
  intros p sg x Hs Hc. apply (infer_tag O _ thm2_nm ('K1 (qT (Fk p sg) '* qT x)) D_thm2).
  - apply concrete_is_self_typed, thm_carrier_concrete.
  - exact HAt.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (thm2_guard_ok ('K1 (qT (Fk p sg) '* qT x))) as G. cbn [gThm] in G.
    rewrite (thmOK_intro p sg x Hs Hc) in G. exact G.
Qed.

Lemma propv_typed_O : forall p sg, soB (sigOfB sg) p = Some SB -> infer O @ propv p sg ==> Sm PropT.
Proof using HAp.
  intros p sg Hs. apply (infer_tag O ('K1 (qT (Fk p sg))) propq_nm ('K1 (qT (Fk p sg))) D_prop).
  - apply concrete_is_self_typed, prop_carrier_concrete.
  - exact HAp.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prop_guard_ok ('K1 (qT (Fk p sg)))) as G. cbn [gProp] in G.
    rewrite (propOK_qT p sg Hs) in G. exact G.
Qed.

Theorem typed_thm2_holds_O : forall v, infer O @ v ==> Sm Thm2 ->
  exists p sg X, v = 'tagged['K1 (qT (Fk p sg) '* X), thm2_nm] /\
    chkB (dqT X) = Some (Fk (Fk p ttT) sg) /\ soB (sigOfB sg) p = Some SB /\ holdsP p sg.
Proof using HOt.
  intros v H. destruct (no_junk O v thm2_nm H) as [f [F [D [-> [Hf [HD HG]]]]]].
  rewrite (HOt _ HD) in HG.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HG' _ (thm2_guard_ok F)) as EG.
  destruct F as [|u|[|a1|a1 a2] P]; cbn [gThm] in EG; try discriminate.
  destruct (thmOK P) eqn:Et; [|discriminate].
  destruct (thmOK_inv P Et) as [p [sg [x [-> [Hs Hc]]]]].
  apply (concrete_type_forces O) in Hf; [subst f|apply thm_carrier_concrete].
  exists p, sg, (qT x). rewrite dqT_qT. split; [reflexivity|]. split; [exact Hc|]. split; [exact Hs|].
  apply holdsB_holdsP. exact (chkB_sound _ _ _ _ Hc).
Qed.

(** Whatever a rule's carrier returns has passed thmchk, so it is a value of Thm2. *)
Theorem rule_decl_sound : forall nm mk, concreteb (ruleC mk) = true ->
  decl_sound O nm (guard1 (ruleC mk) '* pair_elim).
Proof using HAt.
  intros nm mk Hcc k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec (ruleC mk) C)) as E.
  destruct (combination_eq_dec (ruleC mk) C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact Hcc].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (pair_elim_ok _ _ U)) as EU.
  destruct (combination_eq_dec U (Thm2 '* Thm2)); [injection EU as ->|discriminate].
  destruct (ruleC_inv _ _ _ _ Hw) as [P [_ [HP ->]]].
  destruct (thmOK_inv P HP) as [p [sg [x [-> [Hs Hc2]]]]].
  exact (thm2v_typed_O p sg x Hs Hc2).
Qed.

Theorem andI_decl_sound : decl_sound O andI_nm D_andI.
Proof using HAt. exact (rule_decl_sound andI_nm mkA andc_concrete). Qed.
Theorem mp_decl_sound : decl_sound O mp_nm D_mp.
Proof using HAt. exact (rule_decl_sound mp_nm mkM mpc_concrete). Qed.

(** r82's concl, at this ontology. *)
Theorem concl_decl_sound_O : decl_sound O concl_nm D_concl.
Proof using HOt HAp.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec conclc C)) as E.
  destruct (combination_eq_dec conclc C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact conclc_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (concl_elim_ok _ _ U)) as EU.
  unfold conclE in EU. destruct (combination_eq_dec U Thm2) as [->|]; [|discriminate].
  injection EU as ->.
  destruct (typed_thm2_holds_O v Hv) as [p [sg [X [-> [_ [Hs _]]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (conclc_eval _ _ _)) as ->.
  apply propv_typed_O, Hs.
Qed.
End Gen.

(** ** The ontology: r82's three rows and the two rules *)
Definition rows_R : list (Combination * Combination) :=
  [(propq_nm, D_prop); (thm2_nm, D_thm2); (concl_nm, D_concl); (andI_nm, D_andI); (mp_nm, D_mp)].
Definition O_R : Combination := rows rows_R.

Lemma nm_neq : forall m n, m <> n -> Nat.iter m Sm Lf <> Nat.iter n Sm Lf.
Proof. intros m n H E. apply H, iter_Sm_inj, E. Qed.

Lemma O_R_row : forall n D, lookup rows_R n = Some D -> O_R @ n @r tp O_R ==> Sm D.
Proof. intros n D H. pose proof (rows_spec rows_R n (tp O_R)) as R. rewrite H in R. exact R. Qed.

Ltac look := unfold rows_R; cbn [lookup];
  repeat match goal with |- context [combination_eq_dec ?a ?b] =>
    let E := fresh "E" in destruct (combination_eq_dec a b) as [E|E];
      [try (exfalso; apply iter_Sm_inj in E; discriminate E)|try (exfalso; apply E; reflexivity)] end;
  reflexivity.

Lemma O_R_prop : O_R @ propq_nm @r tp O_R ==> Sm D_prop. Proof. apply O_R_row. unfold propq_nm. look. Qed.
Lemma O_R_thm2 : O_R @ thm2_nm @r tp O_R ==> Sm D_thm2. Proof. apply O_R_row. unfold propq_nm, thm2_nm. look. Qed.
Lemma O_R_concl : O_R @ concl_nm @r tp O_R ==> Sm D_concl.
Proof. apply O_R_row. unfold propq_nm, thm2_nm, concl_nm. look. Qed.
Lemma O_R_andI : O_R @ andI_nm @r tp O_R ==> Sm D_andI.
Proof. apply O_R_row. unfold propq_nm, thm2_nm, concl_nm, andI_nm. look. Qed.
Lemma O_R_mp : O_R @ mp_nm @r tp O_R ==> Sm D_mp.
Proof. apply O_R_row. unfold propq_nm, thm2_nm, concl_nm, andI_nm, mp_nm. look. Qed.

Lemma O_R_inv : forall n D, O_R @ n @r tp O_R ==> Sm D ->
  (n = propq_nm /\ D = D_prop) \/ (n = thm2_nm /\ D = D_thm2) \/ (n = concl_nm /\ D = D_concl) \/
  (n = andI_nm /\ D = D_andI) \/ (n = mp_nm /\ D = D_mp).
Proof.
  intros n D H. pose proof (eval_deterministic _ _ H _ (rows_spec rows_R n (tp O_R))) as E.
  unfold rows_R in E. cbn [lookup] in E.
  destruct (combination_eq_dec propq_nm n) as [<-|]; [left; injection E as ->; auto|].
  destruct (combination_eq_dec thm2_nm n) as [<-|]; [right; left; injection E as ->; auto|].
  destruct (combination_eq_dec concl_nm n) as [<-|]; [right; right; left; injection E as ->; auto|].
  destruct (combination_eq_dec andI_nm n) as [<-|]; [right; right; right; left; injection E as ->; auto|].
  destruct (combination_eq_dec mp_nm n) as [<-|]; [right; right; right; right; injection E as ->; auto|discriminate].
Qed.

Lemma O_R_HOt : forall D, O_R @ thm2_nm @r tp O_R ==> Sm D -> D = D_thm2.
Proof. intros D H. pose proof (eval_deterministic _ _ H _ O_R_thm2) as E. injection E as ->. reflexivity. Qed.

Theorem O_R_sound : ontology_sound O_R.
Proof.
  intros n D H. destruct (O_R_inv n D H) as [[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]].
  - apply prop_decl_sound.
  - apply thm2_decl_sound.
  - apply concl_decl_sound_O; [exact O_R_HOt|exact O_R_prop].
  - apply andI_decl_sound, O_R_thm2.
  - apply mp_decl_sound, O_R_thm2.
Qed.

(** ** The types of the rules *)
Theorem andI_type : tp O_R @ 'label[andI_nm] @r (Thm2 '* Thm2) ==> Sm Thm2.
Proof.
  eapply tp_abs; [exact O_R_andI|]. apply elim_of_fwd.
  pose proof (pair_elim_ok andI_nm (tp O_R) (Thm2 '* Thm2)) as E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction].
Qed.
Theorem mp_type : tp O_R @ 'label[mp_nm] @r (Thm2 '* Thm2) ==> Sm Thm2.
Proof.
  eapply tp_abs; [exact O_R_mp|]. apply elim_of_fwd.
  pose proof (pair_elim_ok mp_nm (tp O_R) (Thm2 '* Thm2)) as E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction].
Qed.
Theorem concl_type_R : tp O_R @ 'label[concl_nm] @r Thm2 ==> Sm PropT.
Proof.
  eapply tp_abs; [exact O_R_concl|]. apply elim_of_fwd.
  pose proof (concl_elim_ok concl_nm (tp O_R) Thm2) as E. unfold conclE in E.
  destruct (combination_eq_dec Thm2 Thm2) as [_|n]; [exact E|contradiction].
Qed.

Lemma andI_typed : infer O_R @ andI ==> Sm ('label[andI_nm]).
Proof.
  apply (infer_tag O_R andc andI_nm andc D_andI); [apply concrete_is_self_typed, andc_concrete|exact O_R_andI|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec andc andc) as G. destruct (combination_eq_dec andc andc); [exact G|contradiction].
Qed.
Lemma mp_typed : infer O_R @ mp ==> Sm ('label[mp_nm]).
Proof.
  apply (infer_tag O_R mpc mp_nm mpc D_mp); [apply concrete_is_self_typed, mpc_concrete|exact O_R_mp|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec mpc mpc) as G. destruct (combination_eq_dec mpc mpc); [exact G|contradiction].
Qed.
Lemma concl_typed_R : infer O_R @ concl ==> Sm ('label[concl_nm]).
Proof.
  apply (infer_tag O_R conclc concl_nm conclc D_concl); [apply concrete_is_self_typed, conclc_concrete|exact O_R_concl|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec conclc conclc) as G. destruct (combination_eq_dec conclc conclc); [exact G|contradiction].
Qed.

(** ** The rules always return on theorems at one signature *)
Definition thm2v (p sg x : Combination) : Combination := 'tagged['K1 (qT (Fk p sg) '* qT x), thm2_nm].

Theorem andI_eval : forall p q sg x1 x2,
  soB (sigOfB sg) p = Some SB -> soB (sigOfB sg) q = Some SB ->
  chkB x1 = Some (Fk (Fk p ttT) sg) -> chkB x2 = Some (Fk (Fk q ttT) sg) ->
  andI @ (thm2v p sg x1 '* thm2v q sg x2) ==> thm2v (and2 p q) sg (cAnd sg x1 x2).
Proof.
  intros p q sg x1 x2 Hp Hq H1 H2. unfold andI, thm2v. apply tagged_eval. apply ruleC_ok.
  - exact (mkA_ok p sg x1 thm2_nm q sg x2 thm2_nm).
  - apply thmOK_intro; [apply soB_and; assumption|apply cAnd_ok; assumption].
Qed.

Theorem mp_eval : forall p q sg x1 x2,
  soB (sigOfB sg) (imp2 p q) = Some SB ->
  chkB x1 = Some (Fk (Fk p ttT) sg) -> chkB x2 = Some (Fk (Fk (imp2 p q) ttT) sg) ->
  mp @ (thm2v p sg x1 '* thm2v (imp2 p q) sg x2) ==> thm2v q sg (cMp q sg x1 x2).
Proof.
  intros p q sg x1 x2 Hs H1 H2. unfold mp, thm2v. apply tagged_eval. apply ruleC_ok.
  - exact (mkM_ok p sg x1 thm2_nm p q sg x2 thm2_nm).
  - apply thmOK_intro; [exact (soB_imp _ _ _ Hs)|exact (cMp_ok _ _ _ _ _ H1 H2)].
Qed.

(** ** Examples *)
Lemma thm_andtt_R : infer O_R @ thm_andtt ==> Sm Thm2.
Proof. exact (thm2v_typed_O O_R O_R_thm2 _ _ _ and_tt_sorted s_eqtt_ok). Qed.

(** andI on thm_andtt twice: a theorem of (b && tt == b) && (b && tt == b). *)
Definition and_and_prop : Combination := and2 and_tt_prop and_tt_prop.
Definition thm_and_and : Combination := thm2v and_and_prop sB (cAnd sB s_eqtt s_eqtt).

Theorem andI_example_typed : infer_expression O_R @ (andI @ (thm_andtt '* thm_andtt)) ==> Sm Thm2.
Proof.
  eapply ie_fork; [apply ie_stem, andI_typed|apply ie_stem, pair_typed; exact thm_andtt_R|exact andI_type].
Qed.

Theorem andI_example_value : andI @ (thm_andtt '* thm_andtt) ==> thm_and_and.
Proof. exact (andI_eval _ _ _ _ _ and_tt_sorted and_tt_sorted s_eqtt_ok s_eqtt_ok). Qed.

Lemma thm_and_and_typed : infer O_R @ thm_and_and ==> Sm Thm2.
Proof.
  apply (thm2v_typed_O O_R O_R_thm2); [apply soB_and; exact and_tt_sorted|apply cAnd_ok; exact s_eqtt_ok].
Qed.

Theorem concl_and_and : infer_expression O_R @ (concl @ thm_and_and) ==> Sm PropT /\
  concl @ thm_and_and ==> propv and_and_prop sB.
Proof.
  split.
  - eapply ie_fork; [apply ie_stem, concl_typed_R|apply ie_stem, thm_and_and_typed|apply concl_type_R].
  - unfold concl, thm_and_and, thm2v, propv. apply tagged_eval, conclc_eval.
Qed.

(** mp: from b && tt == b and (b && tt == b) => (not (not b) == b), found by
    searchB, a theorem of not (not b) == b. *)
Definition nn_prop : Combination := eqb2 (not1 (not1 P0)) P0.
Definition imp_prop : Combination := imp2 and_tt_prop nn_prop.
Definition s_imp : Combination := searchB 2 [] imp_prop ttT sB.
Lemma s_imp_ok : chkB s_imp = Some (Fk (Fk imp_prop ttT) sB). Proof. vm_compute. reflexivity. Qed.
Lemma imp_sorted : soB (sigOfB sB) imp_prop = Some SB. Proof. vm_compute. reflexivity. Qed.
Definition thm_imp : Combination := thm2v imp_prop sB s_imp.
Lemma thm_imp_R : infer O_R @ thm_imp ==> Sm Thm2.
Proof. exact (thm2v_typed_O O_R O_R_thm2 _ _ _ imp_sorted s_imp_ok). Qed.

Definition thm_nn : Combination := thm2v nn_prop sB (cMp nn_prop sB s_eqtt s_imp).

Theorem mp_example_typed : infer_expression O_R @ (mp @ (thm_andtt '* thm_imp)) ==> Sm Thm2.
Proof. eapply ie_fork; [apply ie_stem, mp_typed|apply ie_stem, pair_typed; [exact thm_andtt_R|exact thm_imp_R]|exact mp_type]. Qed.

Theorem mp_example_value : mp @ (thm_andtt '* thm_imp) ==> thm_nn.
Proof. exact (mp_eval _ _ _ _ _ imp_sorted s_eqtt_ok s_imp_ok). Qed.

Theorem concl_nn : concl @ thm_nn ==> propv nn_prop sB.
Proof. unfold concl, thm_nn, thm2v, propv. apply tagged_eval, conclc_eval. Qed.

(** ** A misapplication: b && tt == b at [SB] and at [SB; SB].  The pair has
    type Thm2 * Thm2, so andI applied to it has type Thm2, but the new
    certificate is refused (congruence needs one signature) and the
    application has no value. *)
Definition s_eqtt2 : Combination := searchB 2 [] and_tt_prop ttT sBB.
Lemma s_eqtt2_ok : chkB s_eqtt2 = Some (Fk (Fk and_tt_prop ttT) sBB). Proof. vm_compute. reflexivity. Qed.
Lemma and_tt_sorted2 : soB (sigOfB sBB) and_tt_prop = Some SB. Proof. vm_compute. reflexivity. Qed.
Definition thm_andtt2 : Combination := thm2v and_tt_prop sBB s_eqtt2.
Lemma thm_andtt2_R : infer O_R @ thm_andtt2 ==> Sm Thm2.
Proof. exact (thm2v_typed_O O_R O_R_thm2 _ _ _ and_tt_sorted2 s_eqtt2_ok). Qed.

Theorem andI_misapplied_typed : infer_expression O_R @ (andI @ (thm_andtt '* thm_andtt2)) ==> Sm Thm2.
Proof. eapply ie_fork; [apply ie_stem, andI_typed|apply ie_stem, pair_typed; [exact thm_andtt_R|exact thm_andtt2_R]|exact andI_type]. Qed.

Lemma andI_misapplied_refused :
  thmOK (qT (Fk (and2 and_tt_prop and_tt_prop) sB) '* qT (cAnd sB s_eqtt s_eqtt2)) = false.
Proof. vm_compute. reflexivity. Qed.

Theorem andI_misapplied_no_value : forall w, ~ (andI @ (thm_andtt '* thm_andtt2) ==> w).
Proof.
  intros w H. destruct (eval_evaln _ _ H) as [k Hk].
  destruct (evaln_tagged_inv _ _ _ _ _ Hk) as [j [_ Hj]].
  destruct (ruleC_inv _ _ _ _ Hj) as [P [HP [Hacc _]]].
  pose proof (eval_deterministic _ _ HP _ (mkA_ok and_tt_prop sB s_eqtt thm2_nm and_tt_prop sBB s_eqtt2 thm2_nm)) as ->.
  rewrite andI_misapplied_refused in Hacc. discriminate.
Qed.

(** All results at once (one Print Assumptions, about 100 s). *)
Definition r83_results := (cAnd_ok, cMp_ok, O_R_sound, andI_type, mp_type, andI_eval, mp_eval,
  andI_example_typed, andI_example_value, thm_and_and_typed, concl_and_and,
  mp_example_typed, mp_example_value, concl_nn, andI_misapplied_typed, andI_misapplied_no_value).
Print Assumptions r83_results.
