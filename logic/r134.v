(** * r134 (2026-12-06): theorems that store their judgement, flat, on src_type42.
      ThmJ = label[Fk thmJ_nm Lf],  thmJ_nm = Sm^132 Lf,  a theorem: tagged[sg (Fk J c), Fk thmJ_nm Lf].
    As r125, one type of theorems; the value now holds the judgement J beside the certificate c.
    The guard admits the carrier type Sg (Fk J c) when chkSF4 c = J and J is a fork, so a
    hand-built theorem is checked and its stored judgement is exactly what the checker computes.
    Rules (r133's generic carrier, adapted) read J1, J2 from the arguments and do NOT run the
    checker on c1, c2: they check only the template against L2 J1 J2, and fill its holes with
    c1, c2.  Soundness needs only the invariant chkS4 c_i = J_i of typed arguments (chk_sub). *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department divergence.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110 r111 r119 r120 r121 r122 r125 r133.
From Reflect Require r89 r91 r102.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation get_s := BigStep.updates.get_s.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.

(** ** The type *)
Definition thmJ_nm : Combination := Nat.iter 132 Sm Lf.
Definition ThmJ : Combination := 'label[Fk thmJ_nm Lf].
Definition thmJ_of (J c : Combination) : Combination := 'tagged[sg (Fk J c), Fk thmJ_nm Lf].

(** guard, on a carrier type F: F = Sg (Fk J c), J a fork, chkSF4 c = J *)
Definition thmJg_prog : Combination := Eval cbv -[chkSF4 equal get_label get_par sg_nm] in to_tree (star "r" (star "F"
  (''onStem1 (star "m" (''onStem1 (star "X"
        (case3 (Ref "X") (Val 'KI) "u" (Val 'KI) "J" "c"
          (case3 (Ref "J") (Val 'KI) "u" (Val 'KI) "x" "y"
             (Val equal @@ (Val chkSF4 @@ Ref "c") @@ Ref "J"))))
      @@ (Val (get_par sg_nm) @@ Ref "m")))
   @@ (Val get_label @@ Ref "F")))).
Definition thmJ_guard (r : Combination) : Combination := 'wait[thmJg_prog, r].
Definition D_ThmJ (r : Combination) : Combination := thmJ_guard r '* thm_elim.

Definition thmJ_entry : Combination := Eval cbv -[get_par thmJ_nm thmJg_prog thm_elim] in to_tree
  (star "n" (star "a"
    (''onStem1 (star "r" (Val Lf @@ (''wait[Val thmJg_prog, Ref "r"] ''* Val thm_elim)))
       @@ (Val (get_par thmJ_nm) @@ Ref "n")))).

Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged cdither.

Lemma thmJ_guard_hit : forall J c r, chkS4 c = J -> isFk J = true -> thmJ_guard r @ Sg (Fk J c) ==> 'K.
Proof.
  intros J c r HJ Hf. unfold thmJ_guard. apply wait_eval.
  pose proof (get_label_spec (Sg (Fk J c))) as K1; cbn [label_of opt Sg] in K1.
  pose proof (get_par_spec sg_nm (Fk sg_nm (Fk J c))) as K2; cbn [par_of] in K2.
  destruct (combination_eq_dec sg_nm sg_nm) as [_|C]; [|contradiction]; cbn [opt] in K2.
  pose proof (chkSF4_ok c) as K3. rewrite HJ in K3.
  pose proof (equal_eq J) as K4.
  destruct J as [| |x y]; try discriminate.
  destruct (BigStep.typing.app2_inv _ _ _ _ K4) as [e [K5 K6]].
  unfold thmJg_prog, Sg; run.
Qed.

Local Ltac refute_guard H := unfold thmJg_prog in H; repeat (crunch; detx).

Lemma thmJ_guard_inv : forall r F, thmJ_guard r @ F ==> 'K ->
  exists J c, F = Sg (Fk J c) /\ chkS4 c = J /\ isFk J = true.
Proof.
  intros r F H. unfold thmJ_guard in H. apply wait_eval_inv in H.
  pose proof (get_label_spec F) as K1.
  destruct (label_of F) as [m|] eqn:EL; cbn [opt] in K1; [|refute_guard H].
  apply label_of_some in EL. subst F.
  pose proof (get_par_spec sg_nm m) as K2.
  destruct (par_of sg_nm m) as [X|] eqn:EP; cbn [opt] in K2; [|refute_guard H].
  apply par_of_some in EP. subst m.
  destruct X as [|u|J c]; [refute_guard H|refute_guard H|].
  pose proof (chkSF4_ok c) as K3.
  pose proof (equal_bt (chkS4 c) J) as K4.
  destruct J as [|u|x y]; [refute_guard H|refute_guard H|].
  destruct (combination_eq_dec (chkS4 c) (Fk x y)) as [E|E]; cbn [bt] in K4; [|refute_guard H].
  exists (Fk x y), c. split; [reflexivity|split; [exact E|reflexivity]].
Qed.

Lemma thmJ_decl_sound : forall O r, decl_sound O (Fk thmJ_nm r) (D_ThmJ r).
Proof.
  intros O r. apply decl_sound_by_typing_values. intros C U V _ HE.
  exfalso. exact (thm_elim_refuses _ _ _ _ _ HE).
Qed.

Lemma thmJ_entry_inv : forall n a D, thmJ_entry @ n @r a ==> Sm D -> exists r, n = Fk thmJ_nm r /\ D = D_ThmJ r.
Proof.
  intros n a D H; unfold thmJ_entry in H.
  pose proof (get_par_spec thmJ_nm n) as Hp.
  destruct (par_of thmJ_nm n) as [r|] eqn:Ep; cbn [opt] in Hp; crunch.
  eexists; split; [apply par_of_some; eassumption|reflexivity].
Qed.
Lemma thmJ_entry_hit : forall r a, thmJ_entry @ Fk thmJ_nm r @r a ==> Sm (D_ThmJ r).
Proof.
  intros r a; unfold thmJ_entry.
  pose proof (get_par_spec thmJ_nm (Fk thmJ_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec thmJ_nm thmJ_nm); [|contradiction]; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Lemma thmJ_entry_miss : forall n a, par_of thmJ_nm n = None -> thmJ_entry @ n @r a ==> Lf.
Proof.
  intros n a H; unfold thmJ_entry.
  pose proof (get_par_spec thmJ_nm n) as Hp; rewrite H in Hp; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Definition declares_ThmJ (O : Combination) : Prop :=
  forall r D, O @ Fk thmJ_nm r @r tp O ==> Sm D <-> D = D_ThmJ r.

Section ThmJO.
Variable O : Combination.
Hypothesis HT : declares_ThmJ O.
Hypothesis HS : declares_Sg O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

(** Every theorem holds a judgement J and a certificate c with chkS4 c = J; J holds. *)
Theorem ThmJ_holds_O : forall v, v : ThmJ ->
  exists J c, v = thmJ_of J c /\ chkS4 c = J /\ holdsJ J /\ validJ J = true.
Proof.
  intros v H. destruct (no_junk O v _ H) as [x [F [D [-> [Hx [HD HG]]]]]].
  apply (proj1 (HT Lf D)) in HD. subst D.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (thmJ_guard_inv _ _ HG') as [J [c [-> [HJ Hf]]]].
  pose proof (sg_value O HS x _ Hx) as ->.
  exists J, c. split; [reflexivity|]. split; [exact HJ|].
  destruct (chkR4_sound _ _ (chkS4_chkR4 c)) as [E|K].
  - rewrite <- HJ, E in Hf. discriminate Hf.
  - rewrite <- HJ. exact K.
Qed.

Theorem ThmJ_intro_O : forall J c, chkS4 c = J -> isFk J = true -> thmJ_of J c : ThmJ.
Proof.
  intros J c HJ Hf.
  apply (infer_tag O (sg (Fk J c)) (Fk thmJ_nm Lf) (Sg (Fk J c)) (D_ThmJ Lf)).
  - apply sg_typed_one, HS.
  - apply (proj2 (HT Lf (D_ThmJ Lf))); reflexivity.
  - eapply BigStep.typing.app2; [apply guard_of_pair|]. apply thmJ_guard_hit; assumption.
Qed.
End ThmJO.

Theorem ThmJ_logically_sound : forall O, declares_ThmJ O -> declares_Sg O ->
  forall v, infer O @ v ==> Sm ThmJ -> exists J c, chkS4 c = J /\ holdsJ J /\ validJ J = true.
Proof.
  intros O HT HS v H. destruct (ThmJ_holds_O O HT HS v H) as [J [c [_ K]]]. exists J, c. exact K.
Qed.

(** ** The carrier body: argument sg tm '* (u1 '* u2), u_i = thmJ_of J_i c_i.
    It reads (J_i, c_i) from the carriers and runs the checker only on the template. *)
Definition gJ2 : Combination := Eval cbv -[extQ4_1 chkHF subF sg_read get_r get_l get_s thmJ_nm sg_nm sgtab] in
  to_tree (star "a"
   ((star "tm" (star "p" (star "q"
      ((star "X1" (star "X2"
        ((star "L"
          ((star "c"
             ((star "R"
               (Ref "R" ''* (BigStep.updates.tagger_t (fk (Val thmJ_nm) (Val Lf))
                    @@ (BigStep.updates.tagger_t (fk (Val sg_nm)
                          (fk (Ref "R") (Val subF @@ fk (fk (Val get_r @@ Ref "X1") (fk (Val get_r @@ Ref "X2") (Val Lf))) (Ref "c"))))
                        @@ Val 'K))))
              @@ (Val chkHF @@ fk (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "c")) (fk (Ref "L") (Ref "c")))))
           @@ (Val extQ4_1 @@ fk (Ref "tm") (Ref "L"))))
         @@ fk (Val get_l @@ Ref "X1") (fk (Val get_l @@ Ref "X2") (Val Lf)))))
       @@ CVt (Ref "p") @@ CVt (Ref "q")))))
    @@ (Val sg_read @@ (Val 'fst @@ Ref "a")) @@ (Val 'fst @@ (Val 'snd @@ Ref "a")) @@ (Val 'snd @@ (Val 'snd @@ Ref "a")))).

Definition verdJ (tm J1 J2 : Combination) : Combination := chkH (L2 J1 J2) (extT4 tm (L2 J1 J2)).
Definition certJ (tm J1 J2 c1 c2 : Combination) : Combination := sub (Fk c1 (Fk c2 Lf)) (extT4 tm (L2 J1 J2)).

Lemma gJ2_eval : forall tm J1 c1 J2 c2,
  gJ2 @ (sg tm '* (thmJ_of J1 c1 '* thmJ_of J2 c2))
    ==> (verdJ tm J1 J2 '* thmJ_of (verdJ tm J1 J2) (certJ tm J1 J2 c1 c2)).
Proof.
  intros tm J1 c1 J2 c2. unfold verdJ, certJ. set (L := L2 J1 J2). set (c := extT4 tm L).
  set (v := thmJ_of J1 c1 '* thmJ_of J2 c2).
  pose proof (fst_pair (sg tm) v) as F1. pose proof (snd_pair (sg tm) v) as F2.
  pose proof (fst_pair (thmJ_of J1 c1) (thmJ_of J2 c2)) as F3.
  pose proof (snd_pair (thmJ_of J1 c1) (thmJ_of J2 c2)) as F4.
  unfold v in *.
  pose proof (sg_read_ok tm) as D0.
  destruct (tagged_CV (Fk J1 c1) (Fk thmJ_nm Lf)) as (e1 & f1 & d1 & V1 & V2 & V3 & V4).
  destruct (tagged_CV (Fk J2 c2) (Fk thmJ_nm Lf)) as (e2 & f2 & d2 & W1 & W2 & W3 & W4).
  pose proof (get_l_spec (Fk J1 c1)) as A1. pose proof (get_r_spec (Fk J1 c1)) as B1.
  pose proof (get_l_spec (Fk J2 c2)) as A2. pose proof (get_r_spec (Fk J2 c2)) as B2.
  cbn [Lo Ro] in A1, B1, A2, B2.
  pose proof (extQ4_1_ok tm L) as E. fold c in E.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 L c) as K. change (chkHt tableT4 L c) with (chkH L c) in K.
  pose proof (subF_ok (Fk c1 (Fk c2 Lf)) c) as S.
  unfold gJ2, L, L2, thmJ_of, sg in *. run.
Qed.

Definition gJ2g : Combination := comp gateP gJ2.
Definition CtJ2 (tm : Combination) : Combination := comp gJ2g (pr ('K1 (sg tm)) 'I).

Lemma gJ2g_ok : sg_ok gJ2g = true. Proof. vm_compute. reflexivity. Qed.
Lemma CtJ2_ok : forall tm, sg_ok (CtJ2 tm) = true.
Proof. intros tm. unfold CtJ2. rewrite (proj1 (sg_ok_comp_pr _ _)). exact gJ2g_ok. Qed.

Lemma chkS4_certJ : forall tm J1 J2 c1 c2, chkS4 c1 = J1 -> chkS4 c2 = J2 ->
  chkS4 (certJ tm J1 J2 c1 c2) = verdJ tm J1 J2.
Proof.
  intros tm J1 J2 c1 c2 H1 H2. unfold certJ, verdJ. apply chk_sub.
  intros i. destruct i as [|[|j|]|]; cbn [nthP Lo Ro L2]; try assumption; try reflexivity;
    rewrite !nthP_Lf; reflexivity.
Qed.

Lemma CtJ2_eval : forall tm J1 c1 J2 c2, isFk (verdJ tm J1 J2) = true ->
  CtJ2 tm @ (thmJ_of J1 c1 '* thmJ_of J2 c2) ==> thmJ_of (verdJ tm J1 J2) (certJ tm J1 J2 c1 c2).
Proof.
  intros tm J1 c1 J2 c2 Hf. unfold CtJ2. apply CtF_eval. unfold gJ2g. apply comp_iff.
  eexists; split; [apply gJ2_eval|].
  destruct (verdJ tm J1 J2) as [| |a b]; [discriminate|discriminate|apply gateP_fork].
Qed.

Lemma CtJ2_inv : forall tm J1 c1 J2 c2 w, CtJ2 tm @ (thmJ_of J1 c1 '* thmJ_of J2 c2) ==> w ->
  isFk (verdJ tm J1 J2) = true /\ w = thmJ_of (verdJ tm J1 J2) (certJ tm J1 J2 c1 c2).
Proof.
  intros tm J1 c1 J2 c2 w H. unfold CtJ2 in H. apply comp_iff in H as [m [Hm H]].
  apply pr_iff in Hm as [x [y [Hx [Hy ->]]]]. apply K_iff in Hx. apply I_iff in Hy. subst x y.
  unfold gJ2g in H. apply comp_iff in H as [m [Hm H]].
  pose proof (eval_deterministic _ _ Hm _ (gJ2_eval tm J1 c1 J2 c2)) as ->.
  exact (gateP_inv _ _ _ H).
Qed.

(** ** The eliminator: ThmJ '* ThmJ |-> ThmJ, whatever the template *)
Definition thmJE2 : Combination := Eval cbv -[equal] in
  to_tree (star "n" (star "a" (star "U"
    (Val equal @@ Ref "U" @@ Val (ThmJ '* ThmJ) @@ Val (Sm ThmJ) @@ Val Lf)))).
Definition thmJEV (U : Combination) : Combination :=
  if combination_eq_dec U (ThmJ '* ThmJ) then Sm ThmJ else Lf.

Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.
Lemma thmJE2_ok : forall m a U, thmJE2 @ m @r a @r U ==> thmJEV U.
Proof.
  intros m a U. unfold thmJEV.
  pose proof (equal_bt U (ThmJ '* ThmJ)) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold thmJE2 in *; run.
Qed.

Definition D_J2 (tm : Combination) : Combination := guard1 (sty (CtJ2 tm)) '* thmJE2.

Section JSound.
Variable O : Combination.
Hypothesis HT : declares_ThmJ O.
Hypothesis HS : declares_Sg O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Theorem thmJ2_decl_sound : forall tm nm, decl_sound O nm (D_J2 tm).
Proof.
  intros tm nm k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC (CtJ2_ok tm) Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (thmJE2_ok _ _ U)) as EU.
  unfold thmJEV in EU. destruct (combination_eq_dec U _) as [->|]; [|discriminate].
  injection EU as EV. subst V.
  destruct (pair_type_inv O v _ _ Hv) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (ThmJ_holds_O O HT HS v1 Hv1) as [J1 [c1 [-> [H1 _]]]].
  destruct (ThmJ_holds_O O HT HS v2 Hv2) as [J2 [c2 [-> [H2 _]]]].
  apply evaln_eval in Hw. destruct (CtJ2_inv _ _ _ _ _ _ Hw) as [Hf ->].
  apply (ThmJ_intro_O O HT HS); [apply chkS4_certJ; assumption|exact Hf].
Qed.

Theorem thmJ2_typed : forall tm nm, O @ nm @r tp O ==> Sm (D_J2 tm) -> 'tagged[CtJ2 tm, nm] : 'label[nm].
Proof. intros tm nm Hr. exact (genRF_typed O HS (CtJ2 tm) thmJE2 nm (CtJ2_ok tm) Hr). Qed.
End JSound.

Section JTypes.
Variable O : Combination.
Theorem thmJ2_type : forall tm nm, O @ nm @r tp O ==> Sm (D_J2 tm) ->
  tp O @ 'label[nm] @r (ThmJ '* ThmJ) ==> Sm ThmJ.
Proof.
  intros tm nm Hr. eapply tp_abs; [exact Hr|]. apply elim_of_fwd.
  pose proof (thmJE2_ok nm (tp O) (ThmJ '* ThmJ)) as E. unfold thmJEV in E.
  destruct (combination_eq_dec _ _) as [_|n0]; [exact E|contradiction n0; reflexivity].
Qed.
Theorem thmJ2_refuses : forall tm nm U, O @ nm @r tp O ==> Sm (D_J2 tm) -> U <> ThmJ '* ThmJ ->
  tp O @ 'label[nm] @r U ==> Lf.
Proof.
  intros tm nm U Hr HU. eapply tp_abs; [exact Hr|]. apply elim_of_fwd.
  pose proof (thmJE2_ok nm (tp O) U) as E. unfold thmJEV in E.
  destruct (combination_eq_dec _ _) as [|_]; [contradiction|exact E].
Qed.
End JTypes.

(** ** Transitivity *)
Definition trJ_nm : Combination := Nat.iter 133 Sm Lf.
Definition D_trJ : Combination := D_J2 tm_tr.
Definition trJ : Combination := 'tagged[CtJ2 tm_tr, trJ_nm].

Theorem trJ_decl_sound : forall O, declares_ThmJ O -> declares_Sg O -> decl_sound O trJ_nm D_trJ.
Proof. intros O HT HS. apply (thmJ2_decl_sound O HT HS). Qed.

Theorem trJ_eval : forall c1 c2 s f g h, validS s = true ->
  trJ @ (thmJ_of (EqJ s f g) c1 '* thmJ_of (EqJ s g h) c2)
    ==> thmJ_of (EqJ s f h) (certJ tm_tr (EqJ s f g) (EqJ s g h) c1 c2).
Proof.
  intros c1 c2 s f g h V. pose proof (T_tr s f g h V) as E. fold (verdJ tm_tr (EqJ s f g) (EqJ s g h)) in E.
  rewrite <- E. unfold trJ. apply tagged_eval. apply CtJ2_eval. rewrite E. reflexivity.
Qed.
Theorem trJ_no_value : forall c1 c2 s f g s2 g2 h w, EqJ s2 g2 h <> EqJ s g h ->
  ~ trJ @ (thmJ_of (EqJ s f g) c1 '* thmJ_of (EqJ s2 g2 h) c2) ==> w.
Proof.
  intros c1 c2 s f g s2 g2 h w Hne H. unfold trJ in H. apply tagged_eval_inv in H.
  destruct (CtJ2_inv _ _ _ _ _ _ H) as [Hf _]. unfold verdJ in Hf.
  rewrite (T_tr_refused _ _ _ _ _ _ Hne) in Hf. discriminate.
Qed.

Section TrJTypes.
Variable O : Combination.
Hypothesis Hr : O @ trJ_nm @r tp O ==> Sm D_trJ.
Theorem trJ_typed : declares_Sg O -> infer O @ trJ ==> Sm ('label[trJ_nm]).
Proof. intros HS. exact (thmJ2_typed O HS tm_tr trJ_nm Hr). Qed.
Theorem trJ_type : tp O @ 'label[trJ_nm] @r (ThmJ '* ThmJ) ==> Sm ThmJ.
Proof. exact (thmJ2_type O tm_tr trJ_nm Hr). Qed.
Theorem trJ_app_typed : declares_Sg O -> forall t1 t2, infer O @ t1 ==> Sm ThmJ -> infer O @ t2 ==> Sm ThmJ ->
  infer_expression O @ (trJ @ (t1 '* t2)) ==> Sm ThmJ.
Proof.
  intros HS t1 t2 H1 H2.
  eapply ie_fork; [apply ie_stem, trJ_typed, HS|apply ie_stem, pair_typed; [exact H1|exact H2]|exact trJ_type].
Qed.
End TrJTypes.

(** ** An ontology: ThmJ, Sg and the row of trJ *)
Definition O_J0 : Combination := alt thmJ_entry sg_entry.
Definition rows_J : list (Combination * Combination) := [(trJ_nm, D_trJ)].
Definition O_ThmJ : Combination := alt O_J0 (rows rows_J).

Lemma rows_J_partial : forall n, exists p, rows rows_J @ n ==> p.
Proof. intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_J n Lf)) as [p [Hp _]]. eexists; exact Hp. Qed.

Lemma O_J0_inv : forall n a D, O_J0 @ n @r a ==> Sm D ->
  (exists r, n = Fk thmJ_nm r /\ D = D_ThmJ r) \/ (exists x, n = Fk sg_nm x /\ D = D_Sg).
Proof.
  intros n a D H. destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]].
  - injection E as <-. left. exact (thmJ_entry_inv _ _ _ H1).
  - right. exact (sg_entry_inv _ _ _ H2).
  - discriminate E.
Qed.

Lemma O_ThmJ_inv : forall n a D, O_ThmJ @ n @r a ==> Sm D ->
  (exists r, n = Fk thmJ_nm r /\ D = D_ThmJ r) \/ (exists x, n = Fk sg_nm x /\ D = D_Sg) \/ lookup rows_J n = Some D.
Proof.
  intros n a D H. unfold O_ThmJ in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - injection E as <-. destruct (O_J0_inv _ _ _ H1) as [A|A]; [left; exact A|right; left; exact A].
  - right; right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_J n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Lemma O_ThmJ_row : O_ThmJ @ trJ_nm @r tp O_ThmJ ==> Sm D_trJ.
Proof.
  unfold O_ThmJ. apply alt_none.
  - unfold O_J0. apply alt_none; [apply thmJ_entry_miss|apply sg_entry_miss]; reflexivity.
  - exact (rows_spec rows_J trJ_nm (tp O_ThmJ)).
Qed.

Lemma thmJ_sg_names : forall r x, Fk thmJ_nm r <> Fk sg_nm x.
Proof. intros r x E. injection E as E _. vm_compute in E. discriminate E. Qed.

Theorem O_ThmJ_declares : declares_ThmJ O_ThmJ /\ declares_Sg O_ThmJ.
Proof.
  split.
  - intros r D. split.
    + intros H. destruct (O_ThmJ_inv _ _ _ H) as [[r' [E ->]]|[[x [E _]]|E]].
      * injection E as ->. reflexivity.
      * destruct (thmJ_sg_names r x); exact E.
      * discriminate E.
    + intros ->. unfold O_ThmJ. apply alt_some; [|apply rows_J_partial].
      unfold O_J0. apply alt_some; [apply thmJ_entry_hit|].
      pose proof (get_par_spec sg_nm (Fk thmJ_nm r)) as Hp; cbn [par_of] in Hp.
      destruct (combination_eq_dec sg_nm thmJ_nm) as [E|_]; [vm_compute in E; discriminate E|]; cbn [opt] in Hp.
      eexists. unfold sg_entry. run.
  - intros x D. split.
    + intros H. destruct (O_ThmJ_inv _ _ _ H) as [[r [E _]]|[[x' [_ ->]]|E]]; [|reflexivity|].
      * destruct (thmJ_sg_names r x); exact (eq_sym E).
      * discriminate E.
    + intros ->. unfold O_ThmJ. apply alt_some; [|apply rows_J_partial].
      unfold O_J0. apply alt_none; [apply thmJ_entry_miss|apply sg_entry_hit].
      cbn [par_of]. destruct (combination_eq_dec thmJ_nm sg_nm) as [E|_]; [vm_compute in E; discriminate E|reflexivity].
Qed.

Theorem O_ThmJ_sound : ontology_sound O_ThmJ.
Proof.
  destruct O_ThmJ_declares as [HT HS].
  intros n D H. destruct (O_ThmJ_inv _ _ _ H) as [[r [-> ->]]|[[x [-> ->]]|HL]];
    [apply thmJ_decl_sound|apply sg_decl_sound|].
  apply r89.lookup_In in HL. unfold rows_J in HL. cbn [In] in HL.
  destruct HL as [HL|[]]. injection HL as <- <-. exact (trJ_decl_sound O_ThmJ HT HS).
Qed.

(** ** Examples *)
Definition J_x0 : Combination := EqJ sN 'I r102.plus0N.
Definition J_rf : Combination := EqJ sN r102.plus0N r102.plus0N.
Definition thmJ_x0 : Combination := thmJ_of J_x0 r102.cert_x0'.
Definition thmJ_refl : Combination := thmJ_of J_rf c_rf.
Definition cJ_tr : Combination := certJ tm_tr J_x0 J_rf r102.cert_x0' c_rf.

Theorem transJ_example :
  infer O_ThmJ @ thmJ_x0 ==> Sm ThmJ /\ infer O_ThmJ @ thmJ_refl ==> Sm ThmJ /\
  infer_expression O_ThmJ @ (trJ @ (thmJ_x0 '* thmJ_refl)) ==> Sm ThmJ /\
  trJ @ (thmJ_x0 '* thmJ_refl) ==> thmJ_of J_x0 cJ_tr /\
  infer O_ThmJ @ thmJ_of J_x0 cJ_tr ==> Sm ThmJ /\ chkS4 cJ_tr = J_x0.
Proof.
  destruct O_ThmJ_declares as [HT HS].
  assert (H0 : infer O_ThmJ @ thmJ_x0 ==> Sm ThmJ)
    by (apply (ThmJ_intro_O O_ThmJ HT HS); [exact cert_x0_check4|reflexivity]).
  assert (H1 : infer O_ThmJ @ thmJ_refl ==> Sm ThmJ)
    by (apply (ThmJ_intro_O O_ThmJ HT HS); [exact c_rf_check|reflexivity]).
  assert (C : chkS4 cJ_tr = J_x0).
  { unfold cJ_tr. rewrite (chkS4_certJ _ _ _ _ _ cert_x0_check4 c_rf_check). apply T_tr. reflexivity. }
  split; [exact H0|split; [exact H1|split; [exact (trJ_app_typed O_ThmJ O_ThmJ_row HS _ _ H0 H1)|]]].
  split; [exact (trJ_eval _ _ sN 'I r102.plus0N r102.plus0N eq_refl)|].
  split; [|exact C]. apply (ThmJ_intro_O O_ThmJ HT HS); [exact C|reflexivity].
Qed.

Theorem transJ_mismatch_example : forall w, ~ trJ @ (thmJ_x0 '* thmJ_x0) ==> w.
Proof.
  intros w. apply (trJ_no_value _ _ sN 'I r102.plus0N sN 'I r102.plus0N w).
  intros X. vm_compute in X. discriminate X.
Qed.

From Stdlib Require Import NArith.
Eval vm_compute in [r99.nsize gJ2; r99.nsize (CtJ2 tm_tr); r99.nsize thmJE2; r99.nsize thmJg_prog;
  r99.nsize (CtT2 tm_tr); r99.nsize thmg_prog].

Definition r134_results := (thmJ_guard_hit, thmJ_guard_inv, thmJ_decl_sound, ThmJ_holds_O, ThmJ_intro_O,
  ThmJ_logically_sound, gJ2_eval, CtJ2_ok, chkS4_certJ, CtJ2_eval, CtJ2_inv, thmJE2_ok,
  thmJ2_decl_sound, thmJ2_typed, thmJ2_type, thmJ2_refuses,
  (trJ_decl_sound, trJ_eval, trJ_no_value, trJ_typed, trJ_type, trJ_app_typed),
  (O_ThmJ_declares, O_ThmJ_sound, O_ThmJ_row, transJ_example, transJ_mismatch_example)).
Print Assumptions r134_results.

(** ** Cost: a step-counting evaluator (one count per rule of eval), for measurement only.
    It agrees with the proved evaluations (the booleans below). *)
Fixpoint ap (n : nat) (f u : Combination) : option (Combination * N) :=
  match n with O => None | S n =>
  match f with
  | Lf => Some (Sm u, 1%N)
  | Sm a => Some (Fk a u, 1%N)
  | Fk Lf b => Some (b, 1%N)
  | Fk (Sm g) h =>
      match ap n g u with None => None | Some (a, k1) =>
      match ap n h u with None => None | Some (b, k2) =>
      match ap n a b with None => None | Some (v, k3) => Some (v, (k1 + k2 + k3 + 1)%N) end end end
  | Fk (Fk w x) b =>
      match u with
      | Lf => Some (w, 1%N)
      | Sm v => match ap n x v with None => None | Some (r, k) => Some (r, (k + 1)%N) end
      | Fk v1 v2 => match ap n b v1 with None => None | Some (a, k1) =>
                    match ap n a v2 with None => None | Some (r, k2) => Some (r, (k1 + k2 + 1)%N) end end
      end
  end end.
Definition steps (o : option (Combination * N)) : N := match o with Some (_, k) => k | None => 0%N end.
Definition resv (o : option (Combination * N)) : Combination := match o with Some (v, _) => v | None => Lf end.
Definition fuel : nat := Nat.pow 10 5.

(** one step on x = x + 0 and plus0 = plus0: r133 rechecks both certificates, r134 does not *)
Eval vm_compute in (let o := ap fuel trT (thm_x0 '* thm_refl) in
  (steps o, if combination_eq_dec (resv o) (thm_of c_tr) then true else false)).
Eval vm_compute in (let o := ap fuel trJ (thmJ_x0 '* thmJ_refl) in
  (steps o, if combination_eq_dec (resv o) (thmJ_of J_x0 cJ_tr) then true else false)).

(** a chain t_(k+1) = trans t_k refl, from refl: steps per application *)
Fixpoint chain (k : nat) (rule base t : Combination) : list N :=
  match k with O => [] | S k => let o := ap fuel rule (t '* base) in steps o :: chain k rule base (resv o) end.
Eval vm_compute in chain 4 trT thm_refl thm_refl.
Eval vm_compute in chain 4 trJ thmJ_refl thmJ_refl.
