(** * r85 (2026-12-04): the universal quantifier as a type former on programs.
    allT = tagged[allc, allT_nm] takes  code[Nat] '* (qT f '* qT g),  where
    qT f and qT g are quoted programs, so concrete and each its own type, and
    returns the proposition  code (E f g),  the code of r72's type E[f,g]
    (a value of which means: at every numeral, f returns whatever g returns).
    Its eliminator reads the two quoted programs from the argument's type,
    which is the argument itself, checks that the first component is
    code[Nat] and that the quotations are canonical, and returns the type of
    the result, which is the result itself, since codes are concrete:
      label[allT_nm] # (code[Nat] '* (qT f '* qT g)) ==> Sm (code (E f g)).
    So the proposition is a type computed by type application from the
    programs it mentions.  There is no separate logical language and no
    variable: the bound number is the domain code[Nat], and the body is the
    pair of programs compared at every numeral. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows booleans department functions updates identifiers.
From Meta Require m19.
From Reflect Require Import r1 r2 r3 r4 r43 r47 r72.
From Reflect Require r65.
Open Scope string_scope.

Local Notation qP := r65.qP.
Local Notation L := BigStep.functions.left_of.
Local Notation R := BigStep.functions.right_of.

Definition allT_nm : Combination := Nat.iter 75 Sm Lf.
Definition cN : Combination := code Nat.

(** ** The proposition, built from the quoted programs *)
Definition propE (x y : Combination) : Combination := Fk (Fk Lf Lf) (Fk e_nm (Fk (Fk x y) Lf)).
Lemma propE_q : forall f g, propE (qT f) (qT g) = code (E f g).
Proof. intros f g. unfold E. rewrite (identifiers.code_label _ (e_name_concrete f g)). reflexivity. Qed.

(** ** The carrier: v |-> propE (fst (snd v)) (snd (snd v)) *)
Definition allc : Combination := Eval cbv -[e_nm] in to_tree (star "v"
  (fk (Val (Fk Lf Lf)) (fk (Val e_nm) (fk (fk (Val 'fst @@ (Val 'snd @@ Ref "v")) (Val 'snd @@ (Val 'snd @@ Ref "v"))) (Val Lf))))).
Definition allT : Combination := 'tagged[allc, allT_nm].

Lemma allc_concrete : concreteb allc = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The eliminator: reads x, y from U = X '* (x '* y) *)
Definition P1 (U : Combination) : Combination := R (R (stem_of (L U))).
Definition P2 (U : Combination) : Combination := R (R U).
Definition P1t (t : Term) : Term := Val get_r @@ (Val get_r @@ (Val get_s @@ (Val get_l @@ t))).
Definition P2t (t : Term) : Term := Val get_r @@ (Val get_r @@ t).

Definition allT_elim : Combination := Eval cbv -[equal qP dqP get_l get_r get_s e_nm cN] in to_tree
  (star "n" (star "a" (star "U"
    (star "x" (star "y"
      (Val equal @@ (Val cN ''* ((Val qP @@ (Val dqP @@ Ref "x")) ''* (Val qP @@ (Val dqP @@ Ref "y"))))
         @@ Ref "U"
         @@ sm (fk (Val (Fk Lf Lf)) (fk (Val e_nm) (fk (fk (Ref "x") (Ref "y")) (Val Lf))))
         @@ Val Lf))
     @@ P1t (P2t (Ref "U")) @@ P2t (P2t (Ref "U")))))).

Definition allE (U : Combination) : Combination :=
  let x := P1 (P2 U) in let y := P2 (P2 U) in
  if combination_eq_dec (cN '* (qT (dqT x) '* qT (dqT y))) U then Sm (propE x y) else Lf.

(** Probes *)
Example probe_allc : runp 200 (allc @ (cN '* (qT 'I '* qT plus0))) = Some (code (E 'I plus0)).
Proof. vm_compute. reflexivity. Qed.
Example probe_elim : runp 3000 (allT_elim @ allT_nm @r Lf @r (cN '* (qT 'I '* qT plus0))) = Some (Sm (code (E 'I plus0))).
Proof. vm_compute. reflexivity. Qed.
Example probe_elim_bad : runp 3000 (allT_elim @ allT_nm @r Lf @r (code Bool '* (qT 'I '* qT plus0))) = Some Lf.
Proof. vm_compute. reflexivity. Qed.
Example probe_elim_noncanon : runp 3000 (allT_elim @ allT_nm @r Lf @r (cN '* (Fk Lf Lf '* qT plus0))) = Some Lf.
Proof. vm_compute. reflexivity. Qed.

Local Opaque equal qP dqP get_l get_r get_s seF toNP get_par tt eg_prog thm_elim decode_p.

(** ** The carrier and the eliminator, as Rocq functions *)
Lemma allc_eval : forall X x y, allc @ (X '* (x '* y)) ==> propE x y.
Proof.
  intros X x y. pose proof (snd_pair X (x '* y)) as F1. pose proof (fst_pair x y) as F2. pose proof (snd_pair x y) as F3.
  unfold allc, propE. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Lemma allT_elim_ok : forall n a U, allT_elim @ n @r a @r U ==> allE U.
Proof.
  intros n a U. unfold allE, P1, P2.
  pose proof (get_r_spec U) as A1. pose proof (get_r_spec (R U)) as A2.
  set (W := R (R U)) in *.
  pose proof (get_r_spec W) as A3. pose proof (get_r_spec (R W)) as A4.
  pose proof (get_l_spec W) as A5. pose proof (get_s_spec (L W)) as A6.
  pose proof (get_r_spec (stem_of (L W))) as A7. pose proof (get_r_spec (R (stem_of (L W)))) as A8.
  set (x := R (R (stem_of (L W)))) in *. set (y := R (R W)) in *.
  pose proof (dqP_ok x) as D1. pose proof (dqP_ok y) as D2.
  pose proof (r65.qP_ok (dqT x)) as Q1. pose proof (r65.qP_ok (dqT y)) as Q2.
  pose proof (equal_bt (cN '* (qT (dqT x) '* qT (dqT y))) U) as E.
  destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  destruct (combination_eq_dec _ _); cbn [bt] in E2;
  unfold allT_elim, propE; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Local Opaque allT_elim allc.

Lemma allE_at : forall X f g, allE (X '* (qT f '* qT g)) =
  if combination_eq_dec X cN then Sm (code (E f g)) else Lf.
Proof.
  intros X f g. unfold allE, P1, P2. cbn [L R stem_of]. rewrite !dqT_qT, propE_q.
  destruct (combination_eq_dec X cN) as [->|n].
  - destruct (combination_eq_dec _ _) as [_|n]; [reflexivity|contradiction].
  - destruct (combination_eq_dec _ _) as [e|_]; [|reflexivity].
    exfalso. apply n. pose proof (f_equal P1 e) as e'. unfold P1 in e'. cbn [L R stem_of] in e'. congruence.
Qed.

Lemma allE_inv : forall U V, allE U = Sm V -> exists f g, U = cN '* (qT f '* qT g) /\ V = code (E f g).
Proof.
  intros U V. unfold allE.
  destruct (combination_eq_dec _ U) as [HU|]; [|discriminate]. intro H; injection H as <-.
  exists (dqT (P1 (P2 U))), (dqT (P2 (P2 U))). split; [symmetry; exact HU|].
  pose proof (f_equal (fun W => P1 (P2 W)) HU) as Hx. pose proof (f_equal (fun W => P2 (P2 W)) HU) as Hy.
  unfold P1, P2 in Hx, Hy. cbn [L R stem_of] in Hx, Hy. fold (P2 U) in Hx, Hy. fold (P1 (P2 U)) in Hx. fold (P2 (P2 U)) in Hy.
  rewrite <- propE_q, Hx, Hy. reflexivity.
Qed.

(** ** Concreteness: the argument and the proposition are their own types *)
Lemma arg_concrete : forall X f g, concreteb X = true -> concreteb (X '* (qT f '* qT g)) = true.
Proof. intros X f g HX. cbn [concreteb label_pair negb andb]. rewrite HX, !qT_concrete. reflexivity. Qed.

Lemma cN_concrete : concreteb cN = true.
Proof. vm_compute. reflexivity. Qed.

Lemma codeE_concrete : forall f g, concreteb (code (E f g)) = true.
Proof.
  intros f g. unfold E. rewrite (identifiers.code_label _ (e_name_concrete f g)).
  cbn [concreteb label_pair negb andb]. apply e_name_concrete.
Qed.

(** ** allT's declaration is sound, at any ontology: its result is a code, so its own type. *)
Definition D_allT : Combination := guard1 allc '* allT_elim.

Theorem allT_decl_sound : forall O, decl_sound O allT_nm D_allT.
Proof.
  intros O k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec allc C)) as E0.
  destruct (combination_eq_dec allc C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact allc_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (allT_elim_ok _ _ U)) as EU.
  destruct (allE_inv _ _ (eq_sym EU)) as [f [g' [-> ->]]].
  apply (concrete_type_forces O) in Hv; [subst v|apply arg_concrete, cN_concrete].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (allc_eval _ _ _)) as ->.
  rewrite propE_q. apply concrete_is_self_typed, codeE_concrete.
Qed.

(** ** The ontology: r72's family E and allT's row *)
Lemma e_entry_miss : forall n a, par_of e_nm n = None -> e_entry @ n @r a ==> Lf.
Proof.
  intros n a H; unfold e_entry.
  pose proof (get_par_spec e_nm n) as Hp; rewrite H in Hp; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Definition O_A : Combination := alt e_entry (rows [(allT_nm, D_allT)]).

Lemma O_A_E : forall r, O_A @ Fk e_nm r @r tp O_A ==> Sm (D_E r).
Proof.
  intros r; unfold O_A; apply alt_some; [apply e_entry_hit|].
  pose proof (rows_spec [(allT_nm, D_allT)] (Fk e_nm r) Lf) as Rr.
  destruct (appl_inv _ _ _ _ Rr) as [p [Hp _]]. eexists; exact Hp.
Qed.

Lemma O_A_allT : O_A @ allT_nm @r tp O_A ==> Sm D_allT.
Proof.
  unfold O_A; apply alt_none; [apply e_entry_miss; reflexivity|].
  pose proof (rows_spec [(allT_nm, D_allT)] allT_nm (tp O_A)) as Rr. cbn [lookup] in Rr.
  destruct (combination_eq_dec allT_nm allT_nm) as [_|n]; [exact Rr|contradiction].
Qed.

Lemma O_A_inv : forall n D, O_A @ n @r tp O_A ==> Sm D ->
  (exists r, n = Fk e_nm r /\ D = D_E r) \/ (n = allT_nm /\ D = D_allT).
Proof.
  intros n D H; unfold O_A in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E0]]|[[H1 H2]|[x [y [_ E0]]]]]; [|..|discriminate].
  - inversion E0; subst; left; eapply e_entry_inv; exact H1.
  - right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E0. cbn [lookup] in E0.
    destruct (combination_eq_dec allT_nm n) as [<-|]; cbn [opt] in E0; [inversion E0; auto|discriminate].
Qed.

Theorem O_A_sound : ontology_sound O_A.
Proof.
  intros n D H. destruct (O_A_inv n D H) as [[r [-> ->]]|[-> ->]]; [apply e_decl_sound|apply allT_decl_sound].
Qed.

(** ** The type of allT: a proposition, computed from the two programs *)
Theorem allT_type : forall f g,
  tp O_A @ 'label[allT_nm] @r (cN '* (qT f '* qT g)) ==> Sm (code (E f g)).
Proof.
  intros f g. eapply tp_abs; [exact O_A_allT|]. apply elim_of_fwd.
  pose proof (allT_elim_ok allT_nm (tp O_A) (cN '* (qT f '* qT g))) as E0.
  rewrite allE_at in E0. destruct (combination_eq_dec cN cN) as [_|n]; [exact E0|contradiction].
Qed.

(** A domain other than Nat is refused: no type. *)
Theorem allT_refuses : forall X f g, X <> cN ->
  tp O_A @ 'label[allT_nm] @r (X '* (qT f '* qT g)) ==> Lf.
Proof.
  intros X f g HX. eapply tp_abs; [exact O_A_allT|]. apply elim_of_fwd.
  pose proof (allT_elim_ok allT_nm (tp O_A) (X '* (qT f '* qT g))) as E0.
  rewrite allE_at in E0. destruct (combination_eq_dec X cN) as [|_]; [contradiction|exact E0].
Qed.

Theorem allT_bool_refused : forall f g,
  tp O_A @ 'label[allT_nm] @r (code Bool '* (qT f '* qT g)) ==> Lf.
Proof. intros f g. apply allT_refuses. vm_compute. discriminate. Qed.

Lemma allT_typed : infer O_A @ allT ==> Sm ('label[allT_nm]).
Proof.
  apply (infer_tag O_A allc allT_nm allc D_allT); [apply concrete_is_self_typed, allc_concrete|exact O_A_allT|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec allc allc) as G. destruct (combination_eq_dec allc allc); [exact G|contradiction].
Qed.

Lemma allT_eval : forall f g, allT @ (cN '* (qT f '* qT g)) ==> code (E f g).
Proof. intros f g. unfold allT. apply tagged_eval. rewrite <- propE_q. apply allc_eval. Qed.

(** ** r72's family in the combined ontology *)
Theorem E_intro_A : forall k f g, seF @ numeral k @r f @r g ==> tt ->
  infer O_A @ 'tagged['K1 (Nat.iter k Sm Lf), e_name f g] ==> Sm (E f g).
Proof.
  intros k f g Hs.
  apply (infer_tag O_A _ (e_name f g) ('K1 (Nat.iter k Sm Lf)) (D_E (qT (Fk f g)))).
  - apply concrete_is_self_typed, fuel_concrete.
  - apply O_A_E.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    apply (e_guard_hit _ _ f g); [apply dqT_qT|]. rewrite toN_numeral, cnt_iter. exact Hs.
Qed.

Theorem E_holds_A : forall v f g, infer O_A @ v ==> Sm (E f g) ->
  forall n w, g @ numeral n ==> w -> f @ numeral n ==> w.
Proof.
  intros v f g H. destruct (no_junk O_A v _ H) as [c [F [D [-> [Hc [HD HG]]]]]].
  destruct (O_A_inv _ _ HD) as [[r [Eq ->]]|[Eq _]];
    [|cbv [e_name e_nm allT_nm Nat.iter] in Eq; discriminate Eq].
  injection Eq as <-.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [gd [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (e_guard_inv _ _ HG') as [X [f' [g' [-> [Er Hs]]]]].
  cbn [dqT] in Er. rewrite !dqT_qT in Er. injection Er as <- <-. rewrite toN_numeral in Hs.
  exact (seF_sound _ _ _ Hs).
Qed.

(** ** What a proposition built by allT means: if its decoding is inhabited,
    then f and g agree at every numeral. *)
Theorem allT_meaning : forall f g w P v,
  allT @ (cN '* (qT f '* qT g)) ==> w -> decode_p @ w ==> Sm P -> infer O_A @ v ==> Sm P ->
  forall n r, g @ numeral n ==> r -> f @ numeral n ==> r.
Proof.
  intros f g w P v Hw HP Hv.
  pose proof (eval_deterministic _ _ Hw _ (allT_eval f g)) as ->.
  pose proof (eval_deterministic _ _ HP _ (decode_p_code (E f g))) as E0. injection E0 as ->.
  exact (E_holds_A v f g Hv).
Qed.

(** ** The example: for all x, x = x + 0. *)
Definition arg0 : Combination := cN '* (qT 'I '* qT plus0).

Theorem plus0_is_an_E_A : infer O_A @ p_plus0 ==> Sm (E 'I plus0).
Proof. exact (E_intro_A 3 'I plus0 (runp_sound 3000 _ _ seF_plus0)). Qed.

(** allT builds the proposition by evaluation; type application gives its
    type, which is itself; it decodes to E[I, plus0]; the fuel proof of r72
    inhabits that type. *)
Theorem forall_x_plus_0 : exists w P,
  allT @ arg0 ==> w /\ infer O_A @ w ==> Sm w /\ decode_p @ w ==> Sm P /\ infer O_A @ p_plus0 ==> Sm P.
Proof.
  exists (code (E 'I plus0)), (E 'I plus0).
  split; [apply allT_eval|]. split.
  - eapply (tp_sound O_A O_A_sound);
      [exact allT_typed
      |apply concrete_is_self_typed, arg_concrete, cN_concrete
      |apply allT_type
      |apply allT_eval].
  - split; [apply decode_p_code|exact plus0_is_an_E_A].
Qed.

(** All results at once: one traversal of the dependencies. *)
Definition r85_results := (O_A_sound, allT_decl_sound, allT_type, allT_refuses, allT_bool_refused,
  allT_meaning, forall_x_plus_0).
Print Assumptions r85_results.
