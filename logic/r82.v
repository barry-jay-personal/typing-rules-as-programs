(** * r82 (2026-12-04): propositions as an abstract type, and theorems that record them.
    A proposition of the boolean logic (r73) is a term p with a signature sg at
    which p has sort Bool; it holds when p evaluates to tt at every argument
    list sorted by sg.  The abstract type PropT has the values
      propv p sg = tagged[K1 (qT (Fk p sg)), propq_nm]
    whose guard checks, syntactically, that the quoted carrier is a quotation of
    Fk p sg with p of sort Bool at sg.  The type Thm2 has the values
      tagged[K1 (qT (Fk p sg) '* X), thm2_nm]
    whose guard checks the proposition as PropT does and runs the checker chkBP
    on the unquoted certificate X, requiring exactly the statement p = tt at sg.
    The generator concl maps Thm2 to PropT: it reads the proposition a theorem
    records. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r65 r73 r74 r75 r76 r77.
Open Scope string_scope.

(** ** Propositions *)
Definition holdsP (p sg : Combination) : Prop :=
  forall xs, sortedB (sigOfB sg) xs -> evB p xs = ttV.

Lemma holdsB_holdsP : forall p sg, holdsB sg p ttT -> holdsP p sg.
Proof.
  intros p [|u|a b] H xs Hs; cbn [holdsB] in H; unfold UB in H;
    [rewrite (H xs Hs)|rewrite (H xs Hs)|rewrite (H xs)]; reflexivity.
Qed.

Lemma holdsP_holdsB : forall p sg, (forall a b, sg <> Fk a b) -> holdsP p sg -> holdsB sg p ttT.
Proof.
  intros p [|u|a b] Hn H; [| |destruct (Hn a b eq_refl)];
    cbn [holdsB]; intros xs Hs; rewrite (H xs Hs); reflexivity.
Qed.

Definition ceq (a b : Combination) : bool := if combination_eq_dec a b then true else false.
Lemma ceq_true : forall a b, ceq a b = true -> a = b.
Proof. intros a b; unfold ceq; destruct (combination_eq_dec a b); congruence. Qed.
Lemma ceq_refl : forall a, ceq a a = true.
Proof. intros a; unfold ceq; destruct (combination_eq_dec a a); congruence. Qed.

Lemma iter_Sm_inj : forall m n, Nat.iter m Sm Lf = Nat.iter n Sm Lf -> m = n.
Proof. induction m; intros [|n] E; cbn in E; try discriminate; auto. injection E as E. f_equal; auto. Qed.

(** ** The names *)
Definition propq_nm : Combination := Nat.iter 70 Sm Lf.
Definition thm2_nm : Combination := Nat.iter 71 Sm Lf.
Definition concl_nm : Combination := Nat.iter 72 Sm Lf.
Definition PropT : Combination := 'label[propq_nm].
Definition Thm2 : Combination := 'label[thm2_nm].
Definition propv (p sg : Combination) : Combination := 'tagged['K1 (qT (Fk p sg)), propq_nm].

(** ** The proposition check, on a quoted Q:
    dqT Q = Fk p sg, p has sort Bool at sg, and Q = qT (Fk p sg). *)
Definition propOK (Q : Combination) : bool :=
  match dqT Q with
  | Fk p sg => ceq (encOB (soB (sigOfB sg) p)) (Sm (Fk Lf Lf)) && ceq (qT (Fk p sg)) Q
  | _ => false end.

Definition propchk : Combination := Eval cbv -[dqP qP soBP sigOfBP equal] in to_tree (star "Q"
  (case3 (Val dqP @@ (Val 'I @@ Ref "Q")) (Val 'KI) "u" (Val 'KI) "p" "sg"
     (Val equal @@ (Val soBP @@ fk (Val Lf) (fk (Val sigOfBP @@ Ref "sg") (Ref "p"))) @@ Val (Sm (Fk Lf Lf))
        @@ (Val equal @@ (Val qP @@ fk (Ref "p") (Ref "sg")) @@ (Val 'I @@ Ref "Q")) @@ Val 'KI))).

Local Opaque equal chkBP dqP qP soBP sigOfBP get_par.

Lemma propchk_ok : forall Q, propchk @ Q ==> bt (propOK Q).
Proof.
  intros Q. pose proof (dqP_ok Q) as D. unfold propOK.
  destruct (dqT Q) as [|u|p sg] eqn:EQ; [(unfold propchk; evaluate2; repeat first [eassumption | progress evaluate2])..|].
  pose proof (sigOfBP_ok sg) as S1. pose proof (soBP_ok1 (sigOfB sg) p) as S2.
  pose proof (qP_ok (Fk p sg)) as S3.
  pose proof (equal_bt (encOB (soB (sigOfB sg) p)) (Sm (Fk Lf Lf))) as E1.
  destruct (appl_inv _ _ _ _ E1) as [w1 [E1a E1b]].
  pose proof (equal_bt (qT (Fk p sg)) Q) as E2.
  destruct (appl_inv _ _ _ _ E2) as [w2 [E2a E2b]].
  fold (ceq (encOB (soB (sigOfB sg) p)) (Sm (Fk Lf Lf))) in E1b.
  fold (ceq (qT (Fk p sg)) Q) in E2b.
  destruct (ceq (encOB (soB (sigOfB sg) p)) (Sm (Fk Lf Lf))), (ceq (qT (Fk p sg)) Q); cbn [bt andb] in *;
  unfold propchk; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Lemma propOK_inv : forall Q, propOK Q = true ->
  exists p sg, Q = qT (Fk p sg) /\ soB (sigOfB sg) p = Some SB.
Proof.
  intros Q H. unfold propOK in H. destruct (dqT Q) as [|u|p sg]; try discriminate.
  apply andb_prop in H as [H1 H2]. apply ceq_true in H1, H2.
  exists p, sg. split; [auto|].
  destruct (soB (sigOfB sg) p) as [[| |]|]; cbn in H1; try discriminate; reflexivity.
Qed.

Lemma propOK_qT : forall p sg, soB (sigOfB sg) p = Some SB -> propOK (qT (Fk p sg)) = true.
Proof. intros p sg H. unfold propOK. rewrite dqT_qT, H. cbn [encOB tagTB]. rewrite !ceq_refl. reflexivity. Qed.

(** ** PropT: its guard admits K1 Q when propOK Q; its eliminator refuses everything. *)
Definition prop_guard : Combination := Eval cbv -[propchk] in to_tree (star "F"
  (case3 (Ref "F") (Val 'KI) "u" (Val 'KI) "a" "Q"
     (case3 (Ref "a") (Val propchk @@ Ref "Q") "u" (Val 'KI) "x" "y" (Val 'KI)))).
Definition D_prop : Combination := prop_guard '* thm_elim.

Definition gProp (F : Combination) : Combination :=
  match F with Fk Lf Q => bt (propOK Q) | _ => 'KI end.

Local Opaque propchk.

Lemma prop_guard_ok : forall F, prop_guard @ F ==> gProp F.
Proof.
  intros [|u|[|a1|a1 a2] Q]; cbn [gProp];
    unfold prop_guard; evaluate2; repeat first [apply propchk_ok | eassumption | progress evaluate2].
Qed.

(** Every declaration whose eliminator is thm_elim is sound. *)
Lemma refusing_decl_sound : forall O n g, decl_sound O n (g '* thm_elim).
Proof.
  intros O n g. apply decl_sound_by_typing_values. intros C U V _ HE.
  destruct (appl_inv _ _ _ _ HE) as [p [Hp Hq]].
  destruct (appl_inv _ _ _ _ Hp) as [p2 [Hp2 Hq2]].
  destruct (BigStep.typing.app2_inv _ _ _ _ Hp2) as [p3 [Hp3 Hq3]].
  pose proof (eval_deterministic _ _ Hp3 _ (elim_of_pair _ _)) as ->.
  assert (E1 : thm_elim @ n ==> 'K1 ('K1 Lf)) by (unfold thm_elim; evaluate).
  pose proof (eval_deterministic _ _ Hq3 _ E1) as ->.
  assert (E2 : ('K1 ('K1 Lf)) @ tp O ==> 'K1 Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq2 _ E2) as ->.
  assert (E3 : ('K1 Lf) @ U ==> Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq _ E3). discriminate.
Qed.

Lemma prop_decl_sound : forall O, decl_sound O propq_nm D_prop.
Proof. intros O. apply refusing_decl_sound. Qed.

(** ** Thm2: its guard admits K1 (Q '* X) when propOK Q, X is a quotation,
    and the checker maps the unquoted X to exactly p = tt at sg, where
    Q quotes Fk p sg. *)
Definition chkOK (Q X : Combination) : bool :=
  match dqT Q with Fk p sg => ceq (optS (chkB (dqT X))) (Fk (Fk p ttT) sg) | _ => false end.
Definition thmOK (P : Combination) : bool :=
  match P with
  | Fk (Sm (Fk d (Fk f Q))) (Fk g X) =>
      ceq P (Q '* X) && (propOK Q && (ceq (qT (dqT X)) X && chkOK Q X))
  | _ => false end.

Definition thmchk : Combination := Eval cbv -[propchk chkBP dqP qP equal] in to_tree (star "P"
  (case3 (Ref "P") (Val 'KI) "u" (Val 'KI) "a" "b"
    (case3 (Ref "a") (Val 'KI) "c"
       (case3 (Ref "c") (Val 'KI) "u" (Val 'KI) "d" "e"
         (case3 (Ref "e") (Val 'KI) "u" (Val 'KI) "f" "Q"
           (case3 (Ref "b") (Val 'KI) "u" (Val 'KI) "g" "X"
             (Val equal @@ Ref "P" @@ fk (sm (fk (sm (Val 'I)) (fk (Val Lf) (Ref "Q")))) (fk (Val Lf) (Ref "X"))
                @@ (Val propchk @@ Ref "Q"
                      @@ (Val equal @@ (Val qP @@ (Val dqP @@ Ref "X")) @@ Ref "X"
                            @@ (case3 (Val dqP @@ Ref "Q") (Val 'KI) "u" (Val 'KI) "p" "sg"
                                  (Val equal @@ (Val chkBP @@ fk (Val Lf) (Val dqP @@ Ref "X"))
                                     @@ fk (fk (Ref "p") (Val ttT)) (Ref "sg")))
                            @@ Val 'KI)
                      @@ Val 'KI)
                @@ Val 'KI))))
       "x" "y" (Val 'KI)))).

Ltac ko := cbn [thmOK bt]; unfold thmchk; evaluate2; repeat first [eassumption | progress evaluate2].

Lemma thmchk_ok : forall P, thmchk @ P ==> bt (thmOK P).
Proof.
  intros P. destruct P as [|u|a b]; [ko..|].
  destruct a as [|c|a1 a2]; [ko| |ko].
  destruct c as [|c0|d e]; [ko..|].
  destruct e as [|e0|f Q]; [ko..|].
  destruct b as [|g|g X]; [ko..|].
  cbn [thmOK].
  pose proof (equal_bt (Fk (Sm (Fk d (Fk f Q))) (Fk g X)) (Q '* X)) as E1.
  destruct (appl_inv _ _ _ _ E1) as [w1 [E1a E1b]].
  fold (ceq (Fk (Sm (Fk d (Fk f Q))) (Fk g X)) (Q '* X)) in E1b.
  pose proof (propchk_ok Q) as E2.
  pose proof (dqP_ok X) as D1. pose proof (qP_ok (dqT X)) as D2.
  pose proof (equal_bt (qT (dqT X)) X) as E3. destruct (appl_inv _ _ _ _ E3) as [w3 [E3a E3b]].
  fold (ceq (qT (dqT X)) X) in E3b.
  pose proof (dqP_ok Q) as D3. pose proof (chkBP_ok (dqT X)) as D4.
  unfold chkOK. destruct (dqT Q) as [|q0|p sg].
  - destruct (ceq _ (Q '* X)), (propOK Q), (ceq (qT (dqT X)) X); cbn [bt andb] in *;
      unfold thmchk; evaluate2; repeat first [eassumption | progress evaluate2].
  - destruct (ceq _ (Q '* X)), (propOK Q), (ceq (qT (dqT X)) X); cbn [bt andb] in *;
      unfold thmchk; evaluate2; repeat first [eassumption | progress evaluate2].
  - pose proof (equal_bt (optS (chkB (dqT X))) (Fk (Fk p ttT) sg)) as E4.
    destruct (appl_inv _ _ _ _ E4) as [w4 [E4a E4b]].
    fold (ceq (optS (chkB (dqT X))) (Fk (Fk p ttT) sg)) in E4b.
    destruct (ceq _ (Q '* X)), (propOK Q), (ceq (qT (dqT X)) X), (ceq (optS (chkB (dqT X))) (Fk (Fk p ttT) sg));
      cbn [bt andb] in *;
      unfold thmchk; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Lemma thmOK_inv : forall P, thmOK P = true -> exists p sg x,
  P = qT (Fk p sg) '* qT x /\ soB (sigOfB sg) p = Some SB /\ chkB x = Some (Fk (Fk p ttT) sg).
Proof.
  intros P H.
  destruct P as [|u|[|[|c0|d [|e0|f Q]]|a1 a2] [|g|g X]]; cbn [thmOK] in H; try discriminate.
  apply andb_prop in H as [H1 H]. apply andb_prop in H as [H2 H]. apply andb_prop in H as [H3 H4].
  apply ceq_true in H1, H3. rewrite H1.
  destruct (propOK_inv Q H2) as [p [sg [-> Hs]]].
  unfold chkOK in H4. rewrite dqT_qT in H4.
  destruct (chkB (dqT X)) as [S|] eqn:Ec; cbn [optS] in H4; apply ceq_true in H4; [|discriminate].
  exists p, sg, (dqT X). rewrite H3. split; [reflexivity|]. split; [exact Hs|]. rewrite Ec, H4. reflexivity.
Qed.

Lemma thmOK_intro : forall p sg x, soB (sigOfB sg) p = Some SB -> chkB x = Some (Fk (Fk p ttT) sg) ->
  thmOK (qT (Fk p sg) '* qT x) = true.
Proof.
  intros p sg x Hs Hc. unfold thmOK. rewrite ceq_refl, propOK_qT by exact Hs.
  rewrite dqT_qT, ceq_refl. unfold chkOK. rewrite !dqT_qT, Hc. cbn [optS]. apply ceq_refl.
Qed.

Lemma thm_carrier_concrete : forall a b, concreteb ('K1 (qT a '* qT b)) = true.
Proof. intros a b. cbn [concreteb label_pair negb andb]. rewrite !qT_concrete. reflexivity. Qed.
Lemma prop_carrier_concrete : forall a, concreteb ('K1 (qT a)) = true.
Proof. intros a. cbn [concreteb label_pair negb andb]. apply qT_concrete. Qed.

Definition thm2_guard : Combination := Eval cbv -[thmchk] in to_tree (star "F"
  (case3 (Ref "F") (Val 'KI) "u" (Val 'KI) "a" "P"
     (case3 (Ref "a") (Val thmchk @@ Ref "P") "u" (Val 'KI) "x" "y" (Val 'KI)))).
Definition D_thm2 : Combination := thm2_guard '* thm_elim.

Definition gThm (F : Combination) : Combination :=
  match F with Fk Lf P => bt (thmOK P) | _ => 'KI end.

Local Opaque thmchk.

Lemma thm2_guard_ok : forall F, thm2_guard @ F ==> gThm F.
Proof.
  intros [|u|[|a1|a1 a2] P]; cbn [gThm];
    unfold thm2_guard; evaluate2; repeat first [apply thmchk_ok | eassumption | progress evaluate2].
Qed.

Lemma thm2_decl_sound : forall O, decl_sound O thm2_nm D_thm2.
Proof. intros O. apply refusing_decl_sound. Qed.

(** ** concl: a generator from Thm2 to PropT.
    Its carrier reads the quoted proposition Q from tagged[K1 (Q '* X), t]
    (applying the value to Lf gives Q '* X, and that to K gives Q) and tags
    K1 Q with propq_nm. *)
Definition conclc : Combination := Eval cbv -[propq_nm] in to_tree (star "v"
  (BigStep.updates.tagger_t (Val propq_nm) @@ fk (Val Lf) (Ref "v" @@ Val Lf @@ Val 'K))).

Lemma conclc_eval : forall Q X t, conclc @ 'tagged['K1 (Q '* X), t] ==> 'tagged['K1 Q, propq_nm].
Proof. intros Q X t. unfold conclc. evaluate2; repeat first [eassumption | progress evaluate2]. Qed.

Definition concl_elim : Combination := Eval cbv -[equal thm2_nm propq_nm] in to_tree
  (star "n" (star "a" (star "U" (Val equal @@ Ref "U" @@ Val Thm2 @@ Val (Sm PropT) @@ Val Lf)))).
Definition conclE (U : Combination) : Combination :=
  if combination_eq_dec U Thm2 then Sm PropT else Lf.

Lemma concl_elim_ok : forall n a U, concl_elim @ n @r a @r U ==> conclE U.
Proof.
  intros n a U. pose proof (equal_bt U Thm2) as E. destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  unfold conclE. destruct (combination_eq_dec U Thm2); cbn [bt] in E2;
    unfold concl_elim; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Definition D_concl : Combination := guard1 conclc '* concl_elim.
Definition concl : Combination := 'tagged[conclc, concl_nm].
Lemma conclc_concrete : concreteb conclc = true. Proof. vm_compute. reflexivity. Qed.

(** ** The ontology *)
Definition O_PT : Combination := rows [(propq_nm, D_prop); (thm2_nm, D_thm2); (concl_nm, D_concl)].

Lemma names_differ : propq_nm <> thm2_nm /\ propq_nm <> concl_nm /\ thm2_nm <> concl_nm.
Proof. unfold propq_nm, thm2_nm, concl_nm. repeat split; intros E; apply iter_Sm_inj in E; discriminate. Qed.

Lemma O_PT_inv : forall n D, O_PT @ n @r tp O_PT ==> Sm D ->
  (n = propq_nm /\ D = D_prop) \/ (n = thm2_nm /\ D = D_thm2) \/ (n = concl_nm /\ D = D_concl).
Proof.
  intros n D H.
  pose proof (eval_deterministic _ _ H _ (rows_spec [(propq_nm, D_prop); (thm2_nm, D_thm2); (concl_nm, D_concl)] n (tp O_PT))) as E.
  cbn [lookup] in E.
  destruct (combination_eq_dec propq_nm n) as [<-|]; [left; injection E as ->; auto|].
  destruct (combination_eq_dec thm2_nm n) as [<-|]; [right; left; injection E as ->; auto|].
  destruct (combination_eq_dec concl_nm n) as [<-|]; [right; right; injection E as ->; auto|discriminate].
Qed.

Lemma O_PT_prop : O_PT @ propq_nm @r tp O_PT ==> Sm D_prop.
Proof.
  pose proof (rows_spec [(propq_nm, D_prop); (thm2_nm, D_thm2); (concl_nm, D_concl)] propq_nm (tp O_PT)) as R.
  cbn [lookup] in R. destruct (combination_eq_dec propq_nm propq_nm) as [_|n]; [exact R|contradiction].
Qed.
Lemma O_PT_thm2 : O_PT @ thm2_nm @r tp O_PT ==> Sm D_thm2.
Proof.
  pose proof (rows_spec [(propq_nm, D_prop); (thm2_nm, D_thm2); (concl_nm, D_concl)] thm2_nm (tp O_PT)) as R.
  cbn [lookup] in R. destruct names_differ as [N1 [N2 N3]].
  destruct (combination_eq_dec propq_nm thm2_nm) as [|_]; [contradiction|].
  destruct (combination_eq_dec thm2_nm thm2_nm) as [_|n]; [exact R|contradiction].
Qed.
Lemma O_PT_concl : O_PT @ concl_nm @r tp O_PT ==> Sm D_concl.
Proof.
  pose proof (rows_spec [(propq_nm, D_prop); (thm2_nm, D_thm2); (concl_nm, D_concl)] concl_nm (tp O_PT)) as R.
  cbn [lookup] in R. destruct names_differ as [N1 [N2 N3]].
  destruct (combination_eq_dec propq_nm concl_nm) as [|_]; [contradiction|].
  destruct (combination_eq_dec thm2_nm concl_nm) as [|_]; [contradiction|].
  destruct (combination_eq_dec concl_nm concl_nm) as [_|n]; [exact R|contradiction].
Qed.

(** ** Values of PropT and Thm2 *)
Theorem typed_prop_well_sorted : forall v, infer O_PT @ v ==> Sm PropT ->
  exists p sg, v = propv p sg /\ soB (sigOfB sg) p = Some SB.
Proof.
  intros v H. destruct (no_junk O_PT v propq_nm H) as [f [F [D [-> [Hf [HD HG]]]]]].
  destruct (O_PT_inv _ _ HD) as [[_ ->]|[[E _]|[E _]]];
    [|destruct names_differ as [N _]; contradiction|destruct names_differ as [_ [N _]]; contradiction].
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HG' _ (prop_guard_ok F)) as EG.
  destruct F as [|u|[|a1|a1 a2] Q]; cbn [gProp] in EG; try discriminate.
  destruct (propOK Q) eqn:Eq; [|discriminate].
  destruct (propOK_inv Q Eq) as [p [sg [-> Hs]]].
  apply (concrete_type_forces O_PT) in Hf; [subst f|apply prop_carrier_concrete].
  exists p, sg. split; [reflexivity|exact Hs].
Qed.

Theorem typed_thm2_holds : forall v, infer O_PT @ v ==> Sm Thm2 ->
  exists p sg X, v = 'tagged['K1 (qT (Fk p sg) '* X), thm2_nm] /\
    chkB (dqT X) = Some (Fk (Fk p ttT) sg) /\ soB (sigOfB sg) p = Some SB /\ holdsP p sg.
Proof.
  intros v H. destruct (no_junk O_PT v thm2_nm H) as [f [F [D [-> [Hf [HD HG]]]]]].
  destruct (O_PT_inv _ _ HD) as [[E _]|[[_ ->]|[E _]]];
    [destruct names_differ as [N _]; symmetry in E; contradiction| |destruct names_differ as [_ [_ N]]; contradiction].
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HG' _ (thm2_guard_ok F)) as EG.
  destruct F as [|u|[|a1|a1 a2] P]; cbn [gThm] in EG; try discriminate.
  destruct (thmOK P) eqn:Et; [|discriminate].
  destruct (thmOK_inv P Et) as [p [sg [x [-> [Hs Hc]]]]].
  apply (concrete_type_forces O_PT) in Hf; [subst f|apply thm_carrier_concrete].
  exists p, sg, (qT x). rewrite dqT_qT. split; [reflexivity|]. split; [exact Hc|]. split; [exact Hs|].
  apply holdsB_holdsP. exact (chkB_sound _ _ _ _ Hc).
Qed.

Lemma propv_typed : forall p sg, soB (sigOfB sg) p = Some SB -> infer O_PT @ propv p sg ==> Sm PropT.
Proof.
  intros p sg Hs. apply (infer_tag O_PT ('K1 (qT (Fk p sg))) propq_nm ('K1 (qT (Fk p sg))) D_prop).
  - apply concrete_is_self_typed, prop_carrier_concrete.
  - exact O_PT_prop.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prop_guard_ok ('K1 (qT (Fk p sg)))) as G. cbn [gProp] in G.
    rewrite (propOK_qT p sg Hs) in G. exact G.
Qed.

Lemma thm2v_typed : forall p sg x, soB (sigOfB sg) p = Some SB -> chkB x = Some (Fk (Fk p ttT) sg) ->
  infer O_PT @ 'tagged['K1 (qT (Fk p sg) '* qT x), thm2_nm] ==> Sm Thm2.
Proof.
  intros p sg x Hs Hc. apply (infer_tag O_PT _ thm2_nm ('K1 (qT (Fk p sg) '* qT x)) D_thm2).
  - apply concrete_is_self_typed, thm_carrier_concrete.
  - exact O_PT_thm2.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (thm2_guard_ok ('K1 (qT (Fk p sg) '* qT x))) as G. cbn [gThm] in G.
    rewrite (thmOK_intro p sg x Hs Hc) in G. exact G.
Qed.

(** ** concl is sound: its result is a value of PropT. *)
Theorem concl_decl_sound : decl_sound O_PT concl_nm D_concl.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec conclc C)) as E.
  destruct (combination_eq_dec conclc C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O_PT) in Hc; [subst c|exact conclc_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (concl_elim_ok _ _ U)) as EU.
  unfold conclE in EU. destruct (combination_eq_dec U Thm2) as [->|]; [|discriminate].
  injection EU as ->.
  destruct (typed_thm2_holds v Hv) as [p [sg [X [-> [_ [Hs _]]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (conclc_eval _ _ _)) as ->.
  apply propv_typed, Hs.
Qed.

Theorem O_PT_sound : ontology_sound O_PT.
Proof.
  intros n D H. destruct (O_PT_inv n D H) as [[-> ->]|[[-> ->]|[-> ->]]].
  - apply prop_decl_sound.
  - apply thm2_decl_sound.
  - apply concl_decl_sound.
Qed.

Theorem concl_type : tp O_PT @ 'label[concl_nm] @r Thm2 ==> Sm PropT.
Proof.
  eapply tp_abs; [exact O_PT_concl|]. apply elim_of_fwd.
  pose proof (concl_elim_ok concl_nm (tp O_PT) Thm2) as E. unfold conclE in E.
  destruct (combination_eq_dec Thm2 Thm2) as [_|n]; [exact E|contradiction].
Qed.

Lemma concl_typed : infer O_PT @ concl ==> Sm ('label[concl_nm]).
Proof.
  apply (infer_tag O_PT conclc concl_nm conclc D_concl); [apply concrete_is_self_typed, conclc_concrete|exact O_PT_concl|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec conclc conclc) as G. destruct (combination_eq_dec conclc conclc); [exact G|contradiction].
Qed.

(** ** Examples *)
(** b && tt = b as a boolean proposition: (b && tt) == b, at the signature [SB].
    The search, run on the goal (b && tt) == b = tt, finds a certificate. *)
Definition and_tt_prop : Combination := eqb2 (and2 P0 ttT) P0.
Definition s_eqtt : Combination := searchB 2 [] and_tt_prop ttT sB.
Lemma s_eqtt_ok : chkB s_eqtt = Some (Fk (Fk and_tt_prop ttT) sB). Proof. vm_compute. reflexivity. Qed.
Lemma and_tt_sorted : soB (sigOfB sB) and_tt_prop = Some SB. Proof. vm_compute. reflexivity. Qed.

Theorem and_tt_is_a_Prop : infer O_PT @ propv and_tt_prop sB ==> Sm PropT.
Proof. exact (propv_typed _ _ and_tt_sorted). Qed.

Definition thm_andtt : Combination := 'tagged['K1 (qT (Fk and_tt_prop sB) '* qT s_eqtt), thm2_nm].
Theorem and_tt_is_a_Thm2 : infer O_PT @ thm_andtt ==> Sm Thm2.
Proof. exact (thm2v_typed _ _ _ and_tt_sorted s_eqtt_ok). Qed.

(** concl applied to the theorem: the expression has type PropT, and it
    evaluates to the proposition the theorem records. *)
Theorem concl_and_tt_typed : infer_expression O_PT @ (concl @ thm_andtt) ==> Sm PropT.
Proof. eapply ie_fork; [apply ie_stem, concl_typed|apply ie_stem, and_tt_is_a_Thm2|apply concl_type]. Qed.

Theorem concl_and_tt_value : concl @ thm_andtt ==> propv and_tt_prop sB.
Proof. unfold concl, thm_andtt, propv. apply tagged_eval, conclc_eval. Qed.

(** not b is a proposition, but no theorem records it: it fails at b = tt. *)
Theorem not_b_is_a_Prop : infer O_PT @ propv (not1 P0) sB ==> Sm PropT.
Proof. apply propv_typed. vm_compute. reflexivity. Qed.

Definition thm_prop (v : Combination) : Combination :=
  match v with Fk (Sm (Fk Lf (Fk Lf (Fk (Sm (Fk _ (Fk _ A))) _)))) _ => dqT A | _ => Lf end.

Theorem not_b_has_no_Thm2 : forall v, infer O_PT @ v ==> Sm Thm2 -> thm_prop v <> Fk (not1 P0) sB.
Proof.
  intros v H E. destruct (typed_thm2_holds v H) as [p [sg [X [-> [_ [_ U]]]]]].
  cbn [thm_prop] in E. rewrite dqT_qT in E. injection E as -> ->.
  unfold holdsP in U. cbn [sB sigTupB sigOfB tagsOfB tagTB map tupT] in U.
  specialize (U [ttV] ltac:(constructor; [reflexivity|constructor])). vm_compute in U. discriminate.
Qed.

Corollary not_b_no_theorem_value : forall X,
  ~ infer O_PT @ 'tagged['K1 (qT (Fk (not1 P0) sB) '* X), thm2_nm] ==> Sm Thm2.
Proof. intros X H. apply (not_b_has_no_Thm2 _ H). cbn [thm_prop]. apply dqT_qT. Qed.

(** Ill-sorted expressions are not propositions: not applied to the empty
    list, and not b with b a number. *)
Definition prop_of (v : Combination) : Combination :=
  match v with Fk (Sm (Fk Lf (Fk Lf A))) _ => dqT A | _ => Lf end.

Lemma prop_of_typed : forall v p sg, infer O_PT @ v ==> Sm PropT -> prop_of v = Fk p sg ->
  soB (sigOfB sg) p = Some SB.
Proof.
  intros v p sg H E. destruct (typed_prop_well_sorted v H) as [p' [sg' [-> Hs]]].
  cbn [prop_of propv] in E. rewrite dqT_qT in E. injection E as -> ->. exact Hs.
Qed.

Theorem ill_sorted_not_Props :
  ~ infer O_PT @ propv (not1 nilT) sB ==> Sm PropT /\
  ~ infer O_PT @ propv (not1 P0) (sigTupB [SN]) ==> Sm PropT.
Proof.
  split; intros H; pose proof (prop_of_typed _ _ _ H ltac:(cbn [prop_of propv]; apply dqT_qT)) as Hs;
    vm_compute in Hs; discriminate.
Qed.

Definition r82_results := (holdsB_holdsP, holdsP_holdsB, prop_guard_ok, thm2_guard_ok, O_PT_sound,
  typed_prop_well_sorted, typed_thm2_holds, concl_type, and_tt_is_a_Prop, and_tt_is_a_Thm2,
  concl_and_tt_typed, concl_and_tt_value, not_b_is_a_Prop, not_b_has_no_Thm2, not_b_no_theorem_value, ill_sorted_not_Props).
Print Assumptions r82_results.
