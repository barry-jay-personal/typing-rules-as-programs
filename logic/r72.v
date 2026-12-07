(** * r72 (2026-12-04): a proof type whose guard runs a prover.
    In r64 the family Proof[S] admits a carrier K1 X when a small checker,
    run on the certificate X, returns the statement S: the proof is a
    certificate, and the guard only checks it.  Here the family
      E[f,g] = label[Fk e_nm (qT (Fk f g))],
    for programs f, g of Nat -> Nat, admits a carrier K1 X when X is a fuel,
    a stem iterate Sm^k Lf, and the prover of r1, as the tree program seF of
    r4, run with fuel numeral k on f and g, answers tt.  The proof is just the
    fuel: how much computation the prover needs.  The guard runs the whole
    prover, so a value of type E[f,g] exists exactly when the prover, run as
    a tree program, says f = g: proving is evaluation, typed.  What is trusted
    is the prover's soundness proof, machine-checked in Rocq: seF_SE (r4, the
    program derives the specification SE) and SE_sound (r3, SE gives agreement
    at every numeral, in partial correctness).  The programs f, g may contain
    the companion's reserved label shape (numerals do), so the name holds them
    quoted (qT of r47) and the guard unquotes them. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows booleans department functions.
From Meta Require m19.
From Reflect Require Import r1 r2 r3 r4 r43 r47.
Open Scope string_scope.

(** ** Fuel: a stem iterate, turned into a numeral by a tree program. *)
Fixpoint cnt (X : Combination) : nat := match X with Sm u => S (cnt u) | _ => 0 end.
Fixpoint toN (X : Combination) : Combination :=
  match X with Lf => zero | Sm u => succ (toN u) | Fk _ _ => zero end.
Lemma toN_numeral : forall X, toN X = numeral (cnt X).
Proof. induction X as [|u IH|a _ b _]; cbn [toN cnt numeral]; congruence. Qed.

(** succ t = tagged[S2[snd, K1 t], nat_nm], built at run time. *)
Definition succ_t (t : Term) : Term :=
  fk (sm (fk (Val Lf) (fk (sm (Val 'snd)) (fk (Val Lf) t)))) (Val ('S2['K, 'K1 nat_nm])).
Definition toN_body : Combination := Eval cbv in to_tree
  (star "rec" (star "x" (case3 (Ref "x") (Val zero) "u" (succ_t (Ref "rec" @@ Ref "u")) "a" "b" (Val zero)))).
Definition toNP : Combination := Z toN_body.
Lemma toNP_ok : forall X, toNP @ X ==> toN X.
Proof.
  induction X as [|u IH|a _ b _]; cbn [toN]; unfold toNP; apply Z_unfold; fold toNP; unfold toN_body;
    evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** The family *)
Definition e_nm : Combination := Nat.iter 63 Sm Lf.
Definition e_name (f g : Combination) : Combination := Fk e_nm (qT (Fk f g)).
Definition E (f g : Combination) : Combination := 'label[e_name f g].

(** The guard at the name Fk e_nm r: K1 X is admitted when the prover with
    fuel toN X, on the unquoted pair Fk f g of the name, answers tt. *)
Definition eg_prog : Combination := Eval cbv -[seF toNP dqP equal tt] in to_tree (star "r" (star "F"
  (case3 (Ref "F") (Val 'KI) "u" (Val 'KI) "a" "X"
     (case3 (Ref "a")
        (case3 (Val dqP @@ Ref "r") (Val 'KI) "u" (Val 'KI) "f" "g"
           (Val equal @@ (Val seF @@ (Val toNP @@ Ref "X") @@ Ref "f" @@ Ref "g") @@ Val tt))
        "u" (Val 'KI) "x" "y" (Val 'KI))))).
Definition e_guard (r : Combination) : Combination := 'wait[eg_prog, r].
Definition D_E (r : Combination) : Combination := e_guard r '* thm_elim.

Definition e_entry : Combination := Eval cbv -[get_par e_nm eg_prog thm_elim] in to_tree
  (star "n" (star "a"
    (''onStem1 (star "r" (Val Lf @@ (''wait[Val eg_prog, Ref "r"] ''* Val thm_elim)))
       @@ (Val (get_par e_nm) @@ Ref "n")))).
Definition O_E : Combination := alt e_entry no_rows.

Local Opaque equal seF toNP dqP get_par tt.

(** ** The guard: what it admits *)
Lemma e_guard_hit : forall r X f g, dqT r = Fk f g -> seF @ toN X @r f @r g ==> tt ->
  e_guard r @ ('K1 X) ==> 'K.
Proof.
  intros r X f g Er Hs. unfold e_guard. apply wait_eval.
  pose proof (dqP_ok r) as K1. rewrite Er in K1. pose proof (toNP_ok X) as K2.
  pose proof (equal_eq tt) as K3. apply app2_inv in K3 as [e3 [K3 K4]].
  destruct (appl_inv _ _ _ _ Hs) as [s1 [Hs1 Hs2]]. destruct (app2_inv _ _ _ _ Hs1) as [s0 [Hs0 Hs3]].
  unfold eg_prog; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.

Local Ltac refute_guard H := unfold eg_prog in H; repeat (crunch; detx).

Lemma e_guard_inv : forall r F, e_guard r @ F ==> 'K ->
  exists X f g, F = 'K1 X /\ dqT r = Fk f g /\ seF @ toN X @r f @r g ==> tt.
Proof.
  intros r F H. unfold e_guard in H. apply wait_eval_inv in H.
  pose proof (dqP_ok r) as K1.
  destruct F as [|u|[|a1|a1 a2] X]; [refute_guard H|refute_guard H| |refute_guard H|refute_guard H].
  pose proof (toNP_ok X) as K2.
  destruct (dqT r) as [|d|f g] eqn:Er; unfold eg_prog in H; crunch; crunch; crunch; crunch; crunch; detx.
  all: try (crunch; detx).
  all: try (crunch; detx).
  all: try (crunch; detx).
  all: try (crunch; detx).
  match goal with Hs : seF @ toN ?X ==> ?p, Hp : ?p @ ?f ==> ?q, Hq : ?q @ ?g ==> ?s,
                  He : equal @ ?s ==> ?e, He2 : ?e @ tt ==> 'K |- _ =>
    assert (Hall : seF @ toN X @r f @r g ==> s) by (eapply eval_appl; [eapply eval_appl; eassumption|eassumption]);
    assert (Heq : equal @ s @r tt ==> 'K) by (eapply eval_appl; eassumption);
    destruct (combination_eq_dec s tt) as [->|Hne];
    [exists X, f, g; auto|pose proof (eval_deterministic _ _ Heq _ (equal_neq _ _ Hne)) as Ek; discriminate Ek] end.
Qed.

(** ** The family is sound: its eliminator refuses everything. *)
Lemma e_decl_sound : forall O r, decl_sound O (Fk e_nm r) (D_E r).
Proof.
  intros O r. apply decl_sound_by_typing_values. intros C U V _ HE.
  destruct (appl_inv _ _ _ _ HE) as [p [Hp Hq]].
  destruct (appl_inv _ _ _ _ Hp) as [p2 [Hp2 Hq2]].
  destruct (BigStep.typing.app2_inv _ _ _ _ Hp2) as [p3 [Hp3 Hq3]].
  pose proof (eval_deterministic _ _ Hp3 _ (elim_of_pair _ _)) as ->.
  assert (E1 : thm_elim @ Fk e_nm r ==> 'K1 ('K1 Lf)) by (unfold thm_elim; evaluate).
  pose proof (eval_deterministic _ _ Hq3 _ E1) as ->.
  assert (E2 : ('K1 ('K1 Lf)) @ tp O ==> 'K1 Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq2 _ E2) as ->.
  assert (E3 : ('K1 Lf) @ U ==> Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq _ E3). discriminate.
Qed.

Lemma e_entry_inv : forall n a D, e_entry @ n @r a ==> Sm D -> exists r, n = Fk e_nm r /\ D = D_E r.
Proof.
  intros n a D H; unfold e_entry in H.
  pose proof (get_par_spec e_nm n) as Hp.
  destruct (par_of e_nm n) as [r|] eqn:Ep; cbn [opt] in Hp; crunch.
  eexists; split; [apply par_of_some; eassumption|reflexivity].
Qed.

Lemma e_entry_hit : forall r a, e_entry @ Fk e_nm r @r a ==> Sm (D_E r).
Proof.
  intros r a; unfold e_entry.
  pose proof (get_par_spec e_nm (Fk e_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec e_nm e_nm); [|contradiction]; cbn [opt] in Hp. split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Lemma O_E_inv : forall n D, O_E @ n @r tp O_E ==> Sm D -> exists r, n = Fk e_nm r /\ D = D_E r.
Proof.
  intros n D H; unfold O_E in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 Eq]]|[[H1 H2]|[x [y [_ Eq]]]]]; [|..|discriminate].
  - inversion Eq; subst; eapply e_entry_inv; exact H1.
  - assert (Hn : no_rows @ n @r tp O_E ==> Lf) by (unfold no_rows; evaluate).
    pose proof (eval_deterministic _ _ H2 _ Hn); discriminate.
Qed.

Lemma O_E_hit : forall r, O_E @ Fk e_nm r @r tp O_E ==> Sm (D_E r).
Proof. intros r; unfold O_E; apply alt_some; [apply e_entry_hit|]. unfold no_rows; eexists; evaluate. Qed.

Theorem O_E_sound : ontology_sound O_E.
Proof. intros n D H. destruct (O_E_inv n D H) as [r [-> ->]]. apply e_decl_sound. Qed.

(** ** A value of type E[f,g]: the prover said f = g, so f and g agree. *)
Theorem E_holds : forall v f g, infer O_E @ v ==> Sm (E f g) ->
  exists c X, v = 'tagged[c, e_name f g] /\ infer O_E @ c ==> Sm ('K1 X) /\
    seF @ numeral (cnt X) @r f @r g ==> tt /\
    (forall n w, g @ numeral n ==> w -> f @ numeral n ==> w).
Proof.
  intros v f g H. destruct (no_junk O_E v _ H) as [c [F [D [-> [Hc [HD HG]]]]]].
  destruct (O_E_inv _ _ HD) as [r [Eq ->]]. injection Eq as <-.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [gd [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (e_guard_inv _ _ HG') as [X [f' [g' [-> [Er Hs]]]]].
  cbn [dqT] in Er. rewrite !dqT_qT in Er. injection Er as <- <-. rewrite toN_numeral in Hs.
  exists c, X. split; [reflexivity|]. split; [exact Hc|]. split; [exact Hs|].
  exact (seF_sound _ _ _ Hs).
Qed.

(** ** Conversely: whenever the prover with fuel k says f = g, the tagged
    fuel Sm^k Lf has type E[f,g].  So E[f,g] is inhabited exactly when the
    prover, run as a tree program, says f = g. *)
Lemma e_name_concrete : forall f g, concreteb (e_name f g) = true.
Proof. intros f g. unfold e_name. cbn [concreteb label_pair negb andb e_nm Nat.iter]. apply qT_concrete. Qed.

Lemma fuel_concrete : forall k, concreteb ('K1 (Nat.iter k Sm Lf)) = true.
Proof.
  induction k as [|k IH]; [reflexivity|].
  change (Nat.iter (S k) Sm Lf) with (Sm (Nat.iter k Sm Lf)). cbn [concreteb label_pair negb andb] in *. exact IH.
Qed.

Lemma cnt_iter : forall k, cnt (Nat.iter k Sm Lf) = k.
Proof.
  induction k as [|k IH]; [reflexivity|].
  change (Nat.iter (S k) Sm Lf) with (Sm (Nat.iter k Sm Lf)). cbn [cnt]. rewrite IH. reflexivity.
Qed.

Theorem E_intro : forall k f g, seF @ numeral k @r f @r g ==> tt ->
  infer O_E @ 'tagged['K1 (Nat.iter k Sm Lf), e_name f g] ==> Sm (E f g).
Proof.
  intros k f g Hs.
  apply (infer_tag O_E _ (e_name f g) ('K1 (Nat.iter k Sm Lf)) (D_E (qT (Fk f g)))).
  - apply concrete_is_self_typed, fuel_concrete.
  - apply O_E_hit.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    apply (e_guard_hit _ _ f g); [apply dqT_qT|]. rewrite toN_numeral, cnt_iter. exact Hs.
Qed.

(** ** x + 0 = x: the fuel 3, tagged, has type E[I, plus0]. *)
Definition fuel3 : Combination := Nat.iter 3 Sm Lf.
Definition p_plus0 : Combination := 'tagged['K1 fuel3, e_name 'I plus0].

Theorem plus0_is_an_E : infer O_E @ p_plus0 ==> Sm (E 'I plus0).
Proof.
  exact (E_intro 3 'I plus0 (runp_sound 3000 _ _ seF_plus0)).
Qed.

(** ** A false equation, x + 0 = succ x, has no value at any fuel: the
    agreement E_holds gives plus0 @ 0 ==> succ 0, against plus_zero of r1. *)
Theorem plus0_succ_is_empty : forall v, ~ infer O_E @ v ==> Sm (E plus0 m19.sucp).
Proof.
  intros v H. destruct (E_holds _ _ _ H) as [_ [_ [_ [_ [_ Hagree]]]]].
  pose proof (Hagree 0 _ (m19.sucp_eval (numeral 0))) as H1.
  pose proof (plus_zero 0 _ H1) as Ez. cbn [numeral] in Ez. unfold zero, succ in Ez. discriminate Ez.
Qed.

(** All results at once: one traversal of the dependencies. *)
Definition r72_results := (O_E_sound, E_holds, E_intro, plus0_is_an_E, plus0_succ_is_empty).
Print Assumptions r72_results.
