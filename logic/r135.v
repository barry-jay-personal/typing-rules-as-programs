(** * r135 (2026-12-06): every rule of the checker table as a typed constructor of ThmJ (r134).
    Two generic constructors, the rule X = Fk t P held raw in a singleton:
        rule0J : Sg X                    -> ThmJ     (rules without premises)
        rule2J : Sg X '* (ThmJ '* ThmJ)  -> ThmJ     (one or two premises; an unused one is any theorem)
    On theorems (J1, c1), (J2, c2), rule2J builds the certificate node Fk (Sm t) (Fk P (Fk c1 c2))
    and its judgement chkH (L2 J1 J2) (node with holes): the rule check against the stored
    premise judgements, no rechecking of c1, c2.  rule0J builds Fk (Sm t) (Fk P (Fk Lf Lf)) and
    checks it.  Either returns the theorem when the verdict is a fork, else has no value (gateP).
    replay turns any certificate into an expression of constructor applications (with lemma
    theorems at chosen subcertificates); replayW_ok: it is typed ThmJ and evaluates to a theorem
    holding chkS4 c.  Examples: x = x + 0, and m + n = n + m from the two lemmas of r132. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department divergence.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110 r111 r119 r120 r121 r122 r125 r133 r134.
From Reflect Require r89 r91 r102 r132.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation St := BigStep.updates.stem_of.
Local Notation get_s := BigStep.updates.get_s.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.

Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged cdither.

(** ** Rule nodes and their verdicts *)
Definition node (X c1 c2 : Combination) : Combination := Fk (Sm (Lo X)) (Fk (Ro X) (Fk c1 c2)).
Definition rv (X A B : Combination) : Combination :=
  match ruleV4 (Lo X) (Ro X) with
  | Fk (Fk p1 p2) J => if premOK p1 A && premOK p2 B then J else Lf
  | _ => Lf
  end.

Lemma chkS4_node : forall X c1 c2, chkS4 (node X c1 c2) = rv X (chkS4 c1) (chkS4 c2).
Proof. intros. unfold chkS4, node, rv. rewrite chkH_rule. reflexivity. Qed.
Lemma verd_node : forall X A B, chkH (L2 A B) (node X (hole 0) (hole 1)) = rv X A B.
Proof. intros. unfold node, rv. rewrite chkH_rule. reflexivity. Qed.

(** a verdict is Lf or a fork *)
Lemma chkS4_dich : forall c, chkS4 c = Lf \/ isFk (chkS4 c) = true.
Proof.
  intros c. destruct (chkR4_sound _ _ (chkS4_chkR4 c)) as [E|[_ V]]; [left; exact E|right].
  destruct (chkS4 c) as [|u|a b]; [discriminate V|discriminate V|reflexivity].
Qed.

Lemma premOK_Lf_r : forall p, premOK p Lf = true -> p = Lf.
Proof. intros [|u|a b] H; [reflexivity|discriminate H|discriminate H]. Qed.

Lemma rv_anyR : forall X A D, isFk (rv X A Lf) = true -> rv X A D = rv X A Lf.
Proof.
  intros X A D H. unfold rv in *. destruct (ruleV4 _ _) as [| |[| |p1 p2] J]; try reflexivity.
  destruct (premOK p1 A) eqn:E1; cbn [andb] in *; [|reflexivity].
  destruct (premOK p2 Lf) eqn:E2; [|discriminate H].
  apply premOK_Lf_r in E2. subst p2. reflexivity.
Qed.
Lemma rv_anyL : forall X B D, isFk (rv X Lf B) = true -> rv X D B = rv X Lf B.
Proof.
  intros X B D H. unfold rv in *. destruct (ruleV4 _ _) as [| |[| |p1 p2] J]; try reflexivity.
  destruct (premOK p1 Lf) eqn:E1; cbn [andb] in *; [|discriminate H].
  apply premOK_Lf_r in E1. subst p1. reflexivity.
Qed.

(** ** rule2J: carrier body on sg X '* (u1 '* u2) *)
Definition gR2 : Combination := Eval cbv -[chkHF sg_read get_r get_l get_s thmJ_nm sg_nm sgtab] in
  to_tree (star "a"
   ((star "X" (star "p" (star "q"
      ((star "X1" (star "X2"
        ((star "t" (star "P"
          ((star "R"
             (Ref "R" ''* (BigStep.updates.tagger_t (fk (Val thmJ_nm) (Val Lf))
                  @@ (BigStep.updates.tagger_t (fk (Val sg_nm)
                        (fk (Ref "R") (fk (sm (Ref "t")) (fk (Ref "P")
                            (fk (Val get_r @@ Ref "X1") (Val get_r @@ Ref "X2"))))))
                      @@ Val 'K))))
           @@ (Val chkHF @@ fk (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "t"))
                 (fk (fk (Val get_l @@ Ref "X1") (fk (Val get_l @@ Ref "X2") (Val Lf)))
                     (fk (sm (Ref "t")) (fk (Ref "P") (fk (Val (hole 0)) (Val (hole 1))))))))))
         @@ (Val get_l @@ Ref "X") @@ (Val get_r @@ Ref "X"))))
       @@ CVt (Ref "p") @@ CVt (Ref "q")))))
    @@ (Val sg_read @@ (Val 'fst @@ Ref "a")) @@ (Val 'fst @@ (Val 'snd @@ Ref "a")) @@ (Val 'snd @@ (Val 'snd @@ Ref "a")))).

Lemma gR2_eval : forall X J1 c1 J2 c2,
  gR2 @ (sg X '* (thmJ_of J1 c1 '* thmJ_of J2 c2)) ==> (rv X J1 J2 '* thmJ_of (rv X J1 J2) (node X c1 c2)).
Proof.
  intros X J1 c1 J2 c2. rewrite <- (verd_node X J1 J2).
  set (v := thmJ_of J1 c1 '* thmJ_of J2 c2).
  pose proof (fst_pair (sg X) v) as F1. pose proof (snd_pair (sg X) v) as F2.
  pose proof (fst_pair (thmJ_of J1 c1) (thmJ_of J2 c2)) as F3.
  pose proof (snd_pair (thmJ_of J1 c1) (thmJ_of J2 c2)) as F4.
  unfold v in *.
  pose proof (sg_read_ok X) as D0.
  destruct (tagged_CV (Fk J1 c1) (Fk thmJ_nm Lf)) as (e1 & f1 & d1 & V1 & V2 & V3 & V4).
  destruct (tagged_CV (Fk J2 c2) (Fk thmJ_nm Lf)) as (e2 & f2 & d2 & W1 & W2 & W3 & W4).
  pose proof (get_l_spec (Fk J1 c1)) as A1. pose proof (get_r_spec (Fk J1 c1)) as B1.
  pose proof (get_l_spec (Fk J2 c2)) as A2. pose proof (get_r_spec (Fk J2 c2)) as B2.
  pose proof (get_l_spec X) as A0. pose proof (get_r_spec X) as B0.
  cbn [Lo Ro] in A1, B1, A2, B2.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 (L2 J1 J2) (node X (hole 0) (hole 1))) as K.
  change (chkHt tableT4 (L2 J1 J2) (node X (hole 0) (hole 1))) with (chkH (L2 J1 J2) (node X (hole 0) (hole 1))) in K.
  unfold gR2, L2, node, thmJ_of, sg, hole in *. run.
Qed.

Definition rule2C : Combination := comp gateP gR2.
Lemma rule2C_ok : sg_ok rule2C = true. Proof. vm_compute. reflexivity. Qed.

Lemma rule2C_eval : forall X J1 c1 J2 c2, isFk (rv X J1 J2) = true ->
  rule2C @ (sg X '* (thmJ_of J1 c1 '* thmJ_of J2 c2)) ==> thmJ_of (rv X J1 J2) (node X c1 c2).
Proof.
  intros X J1 c1 J2 c2 Hf. unfold rule2C. apply comp_iff.
  eexists; split; [apply gR2_eval|].
  destruct (rv X J1 J2) as [| |a b]; [discriminate|discriminate|apply gateP_fork].
Qed.
Lemma rule2C_inv : forall X J1 c1 J2 c2 w, rule2C @ (sg X '* (thmJ_of J1 c1 '* thmJ_of J2 c2)) ==> w ->
  isFk (rv X J1 J2) = true /\ w = thmJ_of (rv X J1 J2) (node X c1 c2).
Proof.
  intros X J1 c1 J2 c2 w H. unfold rule2C in H. apply comp_iff in H as [m [Hm H]].
  pose proof (eval_deterministic _ _ Hm _ (gR2_eval X J1 c1 J2 c2)) as ->.
  exact (gateP_inv _ _ _ H).
Qed.

(** ** rule0J: carrier body on sg X *)
Definition gR0 : Combination := Eval cbv -[chkHF sg_read get_r get_l thmJ_nm sg_nm sgtab] in
  to_tree (star "a"
   ((star "X"
      ((star "c"
         ((star "R"
            (Ref "R" ''* (BigStep.updates.tagger_t (fk (Val thmJ_nm) (Val Lf))
                 @@ (BigStep.updates.tagger_t (fk (Val sg_nm) (fk (Ref "R") (Ref "c"))) @@ Val 'K))))
          @@ (Val chkHF @@ fk (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "c")) (fk (Val Lf) (Ref "c")))))
       @@ fk (sm (Val get_l @@ Ref "X")) (fk (Val get_r @@ Ref "X") (fk (Val Lf) (Val Lf)))))
    @@ (Val sg_read @@ Ref "a"))).

Lemma gR0_eval : forall X, gR0 @ sg X ==> (chkS4 (node X Lf Lf) '* thmJ_of (chkS4 (node X Lf Lf)) (node X Lf Lf)).
Proof.
  intros X.
  pose proof (sg_read_ok X) as D0.
  pose proof (get_l_spec X) as A0. pose proof (get_r_spec X) as B0.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 Lf (node X Lf Lf)) as K.
  change (chkHt tableT4 Lf (node X Lf Lf)) with (chkS4 (node X Lf Lf)) in K.
  unfold gR0, node, thmJ_of in *. unfold sg at 1. run.
Qed.

Definition rule0C : Combination := comp gateP gR0.
Lemma rule0C_ok : sg_ok rule0C = true. Proof. vm_compute. reflexivity. Qed.

Lemma rule0C_eval : forall X, isFk (chkS4 (node X Lf Lf)) = true ->
  rule0C @ sg X ==> thmJ_of (chkS4 (node X Lf Lf)) (node X Lf Lf).
Proof.
  intros X Hf. unfold rule0C. apply comp_iff.
  eexists; split; [apply gR0_eval|].
  destruct (chkS4 (node X Lf Lf)) as [| |a b]; [discriminate|discriminate|apply gateP_fork].
Qed.
Lemma rule0C_inv : forall X w, rule0C @ sg X ==> w ->
  isFk (chkS4 (node X Lf Lf)) = true /\ w = thmJ_of (chkS4 (node X Lf Lf)) (node X Lf Lf).
Proof.
  intros X w H. unfold rule0C in H. apply comp_iff in H as [m [Hm H]].
  pose proof (eval_deterministic _ _ Hm _ (gR0_eval X)) as ->.
  exact (gateP_inv _ _ _ H).
Qed.

(** ** The eliminators: Sg X '* (ThmJ '* ThmJ) |-> ThmJ  and  Sg X |-> ThmJ, any X *)
Definition ruleE2 : Combination := Eval cbv -[equal get_r get_l get_s sg_nm] in
  to_tree (star "n" (star "a" (star "U"
    ((star "x" (Val equal @@ Ref "U" @@ (BigStep.updates.lab (fk (Val sg_nm) (Ref "x")) ''* Val (ThmJ '* ThmJ))
        @@ Val (Sm ThmJ) @@ Val Lf))
     @@ XU1)))).
Definition ruleEV2 (U : Combination) : Combination :=
  if combination_eq_dec U (Sg (R3c (PU1 U)) '* (ThmJ '* ThmJ)) then Sm ThmJ else Lf.

Lemma ruleE2_ok : forall m a U, ruleE2 @ m @r a @r U ==> ruleEV2 U.
Proof.
  intros m a U. unfold ruleEV2, PU1, R3c, Sg.
  set (P0 := match Lo U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (Lo U)) as A2.
  assert (A2b : get_s @ Lo U ==> P0) by (unfold P0; destruct (Lo U); exact A2). clear A2.
  pose proof (get_r_spec P0) as A3. pose proof (get_r_spec (Ro P0)) as A4.
  pose proof (get_r_spec (Ro (Ro P0))) as A5. pose proof (get_r_spec (Ro (Ro (Ro P0)))) as A6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro P0))))) as A7.
  set (x := Ro (Ro (Ro (Ro (Ro P0))))) in *.
  pose proof (equal_bt U ('label[Fk sg_nm x] '* (ThmJ '* ThmJ))) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold ruleE2, XU1, R3 in *; run.
Qed.

Definition ruleE0 : Combination := Eval cbv -[equal get_r sg_nm] in
  to_tree (star "n" (star "a" (star "U"
    (Val equal @@ Ref "U" @@ BigStep.updates.lab (fk (Val sg_nm) (R3 (Ref "U"))) @@ Val (Sm ThmJ) @@ Val Lf)))).
Definition ruleEV0 (U : Combination) : Combination :=
  if combination_eq_dec U (Sg (R3c U)) then Sm ThmJ else Lf.

Lemma ruleE0_ok : forall m a U, ruleE0 @ m @r a @r U ==> ruleEV0 U.
Proof.
  intros m a U. unfold ruleEV0, R3c, Sg.
  pose proof (get_r_spec U) as A1. pose proof (get_r_spec (Ro U)) as A2. pose proof (get_r_spec (Ro (Ro U))) as A3.
  pose proof (equal_bt U ('label[Fk sg_nm (Ro (Ro (Ro U)))])) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold ruleE0, R3 in *; run.
Qed.

Lemma ruleEV2_at : forall X, ruleEV2 (Sg X '* (ThmJ '* ThmJ)) = Sm ThmJ.
Proof. intros X. unfold ruleEV2. destruct (combination_eq_dec _ _) as [_|n]; [reflexivity|contradiction n; reflexivity]. Qed.
Lemma ruleEV2_inv : forall U V, ruleEV2 U = Sm V -> exists X, U = Sg X '* (ThmJ '* ThmJ) /\ V = ThmJ.
Proof.
  intros U V. unfold ruleEV2. destruct (combination_eq_dec _ _) as [E|]; [|discriminate].
  intros H; injection H as <-. eexists; split; [exact E|reflexivity].
Qed.
Lemma ruleEV0_at : forall X, ruleEV0 (Sg X) = Sm ThmJ.
Proof. intros X. unfold ruleEV0. destruct (combination_eq_dec _ _) as [_|n]; [reflexivity|contradiction n; reflexivity]. Qed.
Lemma ruleEV0_inv : forall U V, ruleEV0 U = Sm V -> exists X, U = Sg X /\ V = ThmJ.
Proof.
  intros U V. unfold ruleEV0. destruct (combination_eq_dec _ _) as [E|]; [|discriminate].
  intros H; injection H as <-. eexists; split; [exact E|reflexivity].
Qed.

Definition rule2J_nm : Combination := Nat.iter 134 Sm Lf.
Definition rule0J_nm : Combination := Nat.iter 135 Sm Lf.
Definition D_rule2J : Combination := guard1 (sty rule2C) '* ruleE2.
Definition D_rule0J : Combination := guard1 (sty rule0C) '* ruleE0.
Definition rule2J : Combination := 'tagged[rule2C, rule2J_nm].
Definition rule0J : Combination := 'tagged[rule0C, rule0J_nm].

(** ** Soundness and typing, for every rule *)
Section RSound.
Variable O : Combination.
Hypothesis HT : declares_ThmJ O.
Hypothesis HS : declares_Sg O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Theorem rule2J_decl_sound : decl_sound O rule2J_nm D_rule2J.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC rule2C_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (ruleE2_ok _ _ U)) as EU.
  destruct (ruleEV2_inv _ _ (eq_sym EU)) as [X [-> ->]].
  destruct (pair_type_inv O v _ _ Hv) as [x [v12 [-> [Hx H12]]]].
  apply (sg_value O HS) in Hx. subst x.
  destruct (pair_type_inv O v12 _ _ H12) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (ThmJ_holds_O O HT HS v1 Hv1) as [J1 [c1 [-> [H1 _]]]].
  destruct (ThmJ_holds_O O HT HS v2 Hv2) as [J2 [c2 [-> [H2 _]]]].
  apply evaln_eval in Hw. destruct (rule2C_inv _ _ _ _ _ _ Hw) as [Hf ->].
  apply (ThmJ_intro_O O HT HS); [|exact Hf]. rewrite chkS4_node, H1, H2. reflexivity.
Qed.

Theorem rule0J_decl_sound : decl_sound O rule0J_nm D_rule0J.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC rule0C_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (ruleE0_ok _ _ U)) as EU.
  destruct (ruleEV0_inv _ _ (eq_sym EU)) as [X [-> ->]].
  apply (sg_value O HS) in Hv. subst v.
  apply evaln_eval in Hw. destruct (rule0C_inv _ _ Hw) as [Hf ->].
  apply (ThmJ_intro_O O HT HS); [reflexivity|exact Hf].
Qed.

Hypothesis H2 : O @ rule2J_nm @r tp O ==> Sm D_rule2J.
Hypothesis H0 : O @ rule0J_nm @r tp O ==> Sm D_rule0J.

Theorem rule2J_typed : rule2J : 'label[rule2J_nm].
Proof. exact (genRF_typed O HS rule2C ruleE2 rule2J_nm rule2C_ok H2). Qed.
Theorem rule0J_typed : rule0J : 'label[rule0J_nm].
Proof. exact (genRF_typed O HS rule0C ruleE0 rule0J_nm rule0C_ok H0). Qed.

Theorem rule2J_type : forall X, tp O @ 'label[rule2J_nm] @r (Sg X '* (ThmJ '* ThmJ)) ==> Sm ThmJ.
Proof.
  intros X. eapply tp_abs; [exact H2|]. apply elim_of_fwd.
  pose proof (ruleE2_ok rule2J_nm (tp O) (Sg X '* (ThmJ '* ThmJ))) as E. rewrite ruleEV2_at in E. exact E.
Qed.
Theorem rule0J_type : forall X, tp O @ 'label[rule0J_nm] @r Sg X ==> Sm ThmJ.
Proof.
  intros X. eapply tp_abs; [exact H0|]. apply elim_of_fwd.
  pose proof (ruleE0_ok rule0J_nm (tp O) (Sg X)) as E. rewrite ruleEV0_at in E. exact E.
Qed.
End RSound.

(** What the constructors compute *)
Theorem rule2J_eval : forall X J1 c1 J2 c2, isFk (rv X J1 J2) = true ->
  rule2J @ (sg X '* (thmJ_of J1 c1 '* thmJ_of J2 c2)) ==> thmJ_of (rv X J1 J2) (node X c1 c2).
Proof. intros. unfold rule2J. apply tagged_eval, rule2C_eval. assumption. Qed.
Theorem rule2J_no_value : forall X J1 c1 J2 c2 w, rv X J1 J2 = Lf ->
  ~ rule2J @ (sg X '* (thmJ_of J1 c1 '* thmJ_of J2 c2)) ==> w.
Proof.
  intros X J1 c1 J2 c2 w E H. unfold rule2J in H. apply tagged_eval_inv in H.
  destruct (rule2C_inv _ _ _ _ _ _ H) as [Hf _]. rewrite E in Hf. discriminate.
Qed.
Theorem rule0J_eval : forall X, isFk (chkS4 (node X Lf Lf)) = true ->
  rule0J @ sg X ==> thmJ_of (chkS4 (node X Lf Lf)) (node X Lf Lf).
Proof. intros. unfold rule0J. apply tagged_eval, rule0C_eval. assumption. Qed.

(** ** Expressions: pairs of expressions, and rule applications *)
Definition pairE (e1 e2 : Combination) : Combination := Fk (Fk (Sm 'pair) e1) e2.

Section PairE.
Variable O : Combination.
Local Ltac tpf := first [apply tp_K1_fwd | apply tp_leaf_fwd | (apply tp_stem; reflexivity)
  | (eapply tp_S2_fwd; [reflexivity|tpf|tpf|tpf])].
Lemma pair_tp : forall T1 T2, exists V, tp O @ 'pair @r T1 ==> Sm V /\ tp O @ V @r T2 ==> Sm (T1 '* T2).
Proof. intros T1 T2. eexists. split; [cbv [pair_comb]; tpf|tpf]. Qed.
Lemma pairE_typed : forall e1 e2 T1 T2, infer_expression O @ e1 ==> Sm T1 -> infer_expression O @ e2 ==> Sm T2 ->
  infer_expression O @ pairE e1 e2 ==> Sm (T1 '* T2).
Proof.
  intros e1 e2 T1 T2 H1 H2. destruct (pair_tp T1 T2) as [V [P1 P2]].
  eapply ie_fork; [eapply ie_fork; [apply ie_stem, concrete_is_self_typed; reflexivity|exact H1|exact P1]|exact H2|exact P2].
Qed.
End PairE.

Lemma pair_ev : forall v1 v2, exists p, 'pair @ v1 ==> p /\ p @ v2 ==> (v1 '* v2).
Proof. intros. eexists. split; cbv [pair_comb]; evaluate. Qed.
Lemma pairE_eval : forall e1 e2 v1 v2, e1 ==> v1 -> e2 ==> v2 -> pairE e1 e2 ==> (v1 '* v2).
Proof.
  intros e1 e2 v1 v2 H1 H2. destruct (pair_ev v1 v2) as [p [P1 P2]].
  eapply eval_pair; [eapply eval_pair; [apply eval_val|exact H1|exact P1]|exact H2|exact P2].
Qed.

Definition app2 (X e1 e2 : Combination) : Combination := Fk (Sm rule2J) (pairE (Sm (sg X)) (pairE e1 e2)).
Definition app0 (X : Combination) : Combination := Fk (Sm rule0J) (Sm (sg X)).

(** A fixed theorem filling an unused premise: reflexivity I = I at N, by rule0J *)
Definition dX : Combination := Fk (tg 0) (tup [sN; 'I]).
Definition dummyE : Combination := app0 dX.

(** ** Replaying a certificate as constructor applications; lem supplies lemma theorems *)
Fixpoint replayW (lem : Combination -> option Combination) (c : Combination) : Combination :=
  match lem c with Some e => e | None =>
  match c with
  | Fk (Sm t) (Fk P (Fk c1 c2)) =>
      match isFk (chkS4 c1), isFk (chkS4 c2) with
      | true, true => app2 (Fk t P) (replayW lem c1) (replayW lem c2)
      | true, false => app2 (Fk t P) (replayW lem c1) dummyE
      | false, true => app2 (Fk t P) dummyE (replayW lem c2)
      | false, false => app0 (Fk t P)
      end
  | _ => Lf
  end end.
Definition replay : Combination -> Combination := replayW (fun _ => None).

Section Replay.
Variable O : Combination.
Hypothesis HT : declares_ThmJ O.
Hypothesis HS : declares_Sg O.
Hypothesis H2 : O @ rule2J_nm @r tp O ==> Sm D_rule2J.
Hypothesis H0 : O @ rule0J_nm @r tp O ==> Sm D_rule0J.

Definition good (c e : Combination) : Prop :=
  exists c', e ==> thmJ_of (chkS4 c) c' /\ chkS4 c' = chkS4 c /\ infer_expression O @ e ==> Sm ThmJ.

Lemma app2_good : forall t P c c1 c2 e1 e2, c = Fk (Sm t) (Fk P (Fk c1 c2)) ->
  forall A B, good A e1 -> good B e2 -> rv (Fk t P) (chkS4 A) (chkS4 B) = chkS4 c -> isFk (chkS4 c) = true ->
  good c (app2 (Fk t P) e1 e2).
Proof.
  intros t P c c1 c2 e1 e2 Ec A B [a1 [E1 [K1 T1]]] [a2 [E2 [K2 T2]]] Hr Hf.
  exists (node (Fk t P) a1 a2). split; [|split].
  - eapply eval_pair; [apply eval_val|apply pairE_eval; [apply eval_val|apply pairE_eval; [exact E1|exact E2]]|].
    rewrite <- Hr. apply rule2J_eval. rewrite Hr. exact Hf.
  - rewrite chkS4_node, K1, K2. exact Hr.
  - eapply ie_fork; [apply ie_stem, (rule2J_typed O HS H2)| |apply (rule2J_type O H2)].
    apply pairE_typed; [apply ie_stem, sg_typed_one, HS|apply pairE_typed; assumption].
Qed.

Lemma app0_good : forall X, isFk (chkS4 (node X Lf Lf)) = true -> good (node X Lf Lf) (app0 X).
Proof.
  intros X Hf. exists (node X Lf Lf). split; [|split; [reflexivity|]].
  - apply eval_arg_value with (v2 := sg X); [apply eval_val|]. apply rule0J_eval, Hf.
  - eapply ie_fork; [apply ie_stem, (rule0J_typed O HS H0)|apply ie_stem, sg_typed_one, HS|apply (rule0J_type O H0)].
Qed.
Lemma dummy_good : good (node dX Lf Lf) dummyE.
Proof. apply app0_good. vm_compute. reflexivity. Qed.

Local Ltac bad H := unfold chkS4, chkH in H; cbn [chkHt] in H; discriminate H.
Theorem replayW_ok : forall lem, (forall c e, lem c = Some e -> isFk (chkS4 c) = true -> good c e) ->
  forall c, isFk (chkS4 c) = true -> good c (replayW lem c).
Proof.
  intros lem HL. fix IH 1. intros c Hf.
  destruct (lem c) as [e|] eqn:EL.
  { replace (replayW lem c) with e by (destruct c; cbn [replayW]; rewrite EL; reflexivity). exact (HL c e EL Hf). }
  destruct c as [|u|h d]; [bad Hf|bad Hf|].
  destruct h as [|t|hx hy];
    [unfold chkS4, chkH in Hf; cbn [chkHt] in Hf; rewrite nthP_Lf in Hf; discriminate Hf| |bad Hf].
  destruct d as [|u|P cs]; [bad Hf|bad Hf|].
  destruct cs as [|u|c1 c2]; [bad Hf|bad Hf|].
  cbn [replayW]. rewrite EL.
  pose proof (chkS4_node (Fk t P) c1 c2) as Ec. unfold node in Ec. cbn [Lo Ro] in Ec. rewrite Ec in Hf.
  destruct (chkS4_dich c1) as [L1|F1]; destruct (chkS4_dich c2) as [L2|F2].
  - rewrite L1, L2 in *. cbn [isFk].
    assert (E0 : chkS4 (Fk (Sm t) (Fk P (Fk c1 c2))) = chkS4 (node (Fk t P) Lf Lf))
      by (rewrite Ec, chkS4_node; reflexivity).
    unfold good. rewrite E0. apply app0_good. rewrite <- E0, Ec. exact Hf.
  - rewrite L1, F2 in *. cbn [isFk].
    eapply (app2_good t P _ c1 c2 _ _ eq_refl _ c2 dummy_good (IH c2 F2)); [|rewrite Ec; exact Hf].
    rewrite Ec. apply rv_anyL. exact Hf.
  - rewrite F1, L2 in *. cbn [isFk].
    eapply (app2_good t P _ c1 c2 _ _ eq_refl c1 _ (IH c1 F1) dummy_good); [|rewrite Ec; exact Hf].
    rewrite Ec. apply rv_anyR. exact Hf.
  - rewrite F1, F2. eapply (app2_good t P _ c1 c2 _ _ eq_refl c1 c2 (IH c1 F1) (IH c2 F2)); [|rewrite Ec; exact Hf].
    rewrite Ec. reflexivity.
Qed.

Corollary replay_ok : forall c, isFk (chkS4 c) = true -> good c (replay c).
Proof. apply replayW_ok. intros c e E. discriminate E. Qed.
End Replay.

(** Refusals: other argument types have no type of application. *)
Section Refuse.
Variable O : Combination.
Theorem rule2J_refuses : O @ rule2J_nm @r tp O ==> Sm D_rule2J ->
  forall U, (forall X, U <> Sg X '* (ThmJ '* ThmJ)) -> tp O @ 'label[rule2J_nm] @r U ==> Lf.
Proof.
  intros H2 U HU. eapply tp_abs; [exact H2|]. apply elim_of_fwd.
  pose proof (ruleE2_ok rule2J_nm (tp O) U) as E. unfold ruleEV2 in E.
  destruct (combination_eq_dec _ _) as [e|_]; [destruct (HU _ e)|exact E].
Qed.
Theorem rule0J_refuses : O @ rule0J_nm @r tp O ==> Sm D_rule0J ->
  forall U, (forall X, U <> Sg X) -> tp O @ 'label[rule0J_nm] @r U ==> Lf.
Proof.
  intros H0 U HU. eapply tp_abs; [exact H0|]. apply elim_of_fwd.
  pose proof (ruleE0_ok rule0J_nm (tp O) U) as E. unfold ruleEV0 in E.
  destruct (combination_eq_dec _ _) as [e|_]; [destruct (HU _ e)|exact E].
Qed.
End Refuse.

(** ** A forged theorem has no type: the stored judgement must be what the checker computes *)
Theorem forged_ThmJ_has_no_type : forall O, declares_ThmJ O -> declares_Sg O ->
  forall J c, chkS4 c <> J -> ~ infer O @ thmJ_of J c ==> Sm ThmJ.
Proof.
  intros O HT HS J c Hne H. destruct (ThmJ_holds_O O HT HS _ H) as [J' [c' [E [Hc _]]]].
  unfold thmJ_of in E. injection E as E1 E2. subst. exact (Hne eq_refl).
Qed.

(** ** The ontology: ThmJ, Sg, rule2J, rule0J *)
Definition rows_R5 : list (Combination * Combination) := [(rule2J_nm, D_rule2J); (rule0J_nm, D_rule0J)].
Definition O_R5 : Combination := alt O_J0 (rows rows_R5).

Lemma rows_R5_partial : forall n, exists p, rows rows_R5 @ n ==> p.
Proof. intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_R5 n Lf)) as [p [Hp _]]. eexists; exact Hp. Qed.

Lemma O_R5_inv : forall n a D, O_R5 @ n @r a ==> Sm D ->
  (exists r, n = Fk thmJ_nm r /\ D = D_ThmJ r) \/ (exists x, n = Fk sg_nm x /\ D = D_Sg) \/ lookup rows_R5 n = Some D.
Proof.
  intros n a D H. unfold O_R5 in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - injection E as <-. destruct (O_J0_inv _ _ _ H1) as [A|A]; [left; exact A|right; left; exact A].
  - right; right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_R5 n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Lemma O_R5_row2 : O_R5 @ rule2J_nm @r tp O_R5 ==> Sm D_rule2J.
Proof.
  unfold O_R5. apply alt_none.
  - unfold O_J0. apply alt_none; [apply thmJ_entry_miss|apply sg_entry_miss]; reflexivity.
  - exact (rows_spec rows_R5 rule2J_nm (tp O_R5)).
Qed.
Lemma O_R5_row0 : O_R5 @ rule0J_nm @r tp O_R5 ==> Sm D_rule0J.
Proof.
  unfold O_R5. apply alt_none.
  - unfold O_J0. apply alt_none; [apply thmJ_entry_miss|apply sg_entry_miss]; reflexivity.
  - exact (rows_spec rows_R5 rule0J_nm (tp O_R5)).
Qed.

Theorem O_R5_declares : declares_ThmJ O_R5 /\ declares_Sg O_R5.
Proof.
  split.
  - intros r D. split.
    + intros H. destruct (O_R5_inv _ _ _ H) as [[r' [E ->]]|[[x [E _]]|E]].
      * injection E as ->. reflexivity.
      * destruct (thmJ_sg_names r x); exact E.
      * discriminate E.
    + intros ->. unfold O_R5. apply alt_some; [|apply rows_R5_partial].
      unfold O_J0. apply alt_some; [apply thmJ_entry_hit|].
      pose proof (get_par_spec sg_nm (Fk thmJ_nm r)) as Hp; cbn [par_of] in Hp.
      destruct (combination_eq_dec sg_nm thmJ_nm) as [E|_]; [vm_compute in E; discriminate E|]; cbn [opt] in Hp.
      eexists. unfold sg_entry. run.
  - intros x D. split.
    + intros H. destruct (O_R5_inv _ _ _ H) as [[r [E _]]|[[x' [_ ->]]|E]]; [|reflexivity|].
      * destruct (thmJ_sg_names r x); exact (eq_sym E).
      * discriminate E.
    + intros ->. unfold O_R5. apply alt_some; [|apply rows_R5_partial].
      unfold O_J0. apply alt_none; [apply thmJ_entry_miss|apply sg_entry_hit].
      cbn [par_of]. destruct (combination_eq_dec thmJ_nm sg_nm) as [E|_]; [vm_compute in E; discriminate E|reflexivity].
Qed.

Theorem O_R5_sound : ontology_sound O_R5.
Proof.
  destruct O_R5_declares as [HT HS].
  intros n D H. destruct (O_R5_inv _ _ _ H) as [[r [-> ->]]|[[x [-> ->]]|HL]];
    [apply thmJ_decl_sound|apply sg_decl_sound|].
  apply r89.lookup_In in HL. unfold rows_R5 in HL. cbn [In] in HL.
  destruct HL as [HL|[HL|[]]]; injection HL as <- <-;
    [exact (rule2J_decl_sound O_R5 HT HS)|exact (rule0J_decl_sound O_R5 HT HS)].
Qed.

Theorem O_R5_logically_sound : forall v, infer O_R5 @ v ==> Sm ThmJ ->
  exists J c, chkS4 c = J /\ holdsJ J /\ validJ J = true.
Proof. destruct O_R5_declares as [HT HS]. exact (ThmJ_logically_sound O_R5 HT HS). Qed.

Theorem typed_ThmJ_expressions_are_theorems : forall e w, infer_expression O_R5 @ e ==> Sm ThmJ -> e ==> w ->
  exists J c, w = thmJ_of J c /\ chkS4 c = J /\ holdsJ J /\ validJ J = true.
Proof.
  destruct O_R5_declares as [HT HS]. intros e w H He.
  exact (ThmJ_holds_O O_R5 HT HS w (r91.expression_sound O_R5 O_R5_sound e w _ H He)).
Qed.

(** ** Examples *)
Lemma replay_R5 : forall c, isFk (chkS4 c) = true ->
  infer_expression O_R5 @ replay c ==> Sm ThmJ /\
  exists c', replay c ==> thmJ_of (chkS4 c) c' /\ infer O_R5 @ thmJ_of (chkS4 c) c' ==> Sm ThmJ.
Proof.
  destruct O_R5_declares as [HT HS]. intros c Hf.
  destruct (replay_ok O_R5 HS O_R5_row2 O_R5_row0 c Hf) as [c' [E [K T]]].
  split; [exact T|]. exists c'. split; [exact E|]. apply (ThmJ_intro_O O_R5 HT HS); [exact K|exact Hf].
Qed.

(** x = x + 0, built from constructor applications only *)
Definition x0_built : Combination := replay r102.cert_x0'.
Theorem x_plus_0_built : infer_expression O_R5 @ x0_built ==> Sm ThmJ /\
  exists c', x0_built ==> thmJ_of (EqJ sN 'I r102.plus0N) c' /\
             infer O_R5 @ thmJ_of (EqJ sN 'I r102.plus0N) c' ==> Sm ThmJ.
Proof.
  pose proof (replay_R5 r102.cert_x0') as R. rewrite cert_x0_check4 in R. exact (R eq_refl).
Qed.

(** m + n = n + m from the two lemma theorems of r132, used as premises *)
Definition J_lemA : Combination := EqJ sN 'I r102.plus0N.
Definition J_lemB : Combination := EqJ (Fk sN sN) r132.plusSR r132.sucPlus.
Definition thmJ_lemA : Combination := thmJ_of J_lemA r132.cert_lemA.
Definition thmJ_lemB : Combination := thmJ_of J_lemB r132.cert_lemB.
Definition lemAB (c : Combination) : option Combination :=
  if ceq c r132.cert_lemA then Some (Sm thmJ_lemA) else
  if ceq c r132.cert_lemB then Some (Sm thmJ_lemB) else None.
Definition comm_built : Combination := replayW lemAB r132.cert_comm.
Definition J_comm : Combination := EqJ (Fk sN sN) r102.plusP (comp r102.plusP (pr 'snd 'fst)).

Theorem lemmas_typed : infer O_R5 @ thmJ_lemA ==> Sm ThmJ /\ infer O_R5 @ thmJ_lemB ==> Sm ThmJ.
Proof.
  destruct O_R5_declares as [HT HS].
  split; apply (ThmJ_intro_O O_R5 HT HS); first [exact r132.lemA_check|exact r132.lemB_check|reflexivity].
Qed.

Theorem plus_comm_built : infer_expression O_R5 @ comm_built ==> Sm ThmJ /\
  exists c', comm_built ==> thmJ_of J_comm c' /\ infer O_R5 @ thmJ_of J_comm c' ==> Sm ThmJ.
Proof.
  destruct O_R5_declares as [HT HS]. destruct lemmas_typed as [TA TB].
  assert (HL : forall c e, lemAB c = Some e -> isFk (chkS4 c) = true -> good O_R5 c e).
  { intros c e E _. unfold lemAB in E.
    destruct (ceq c r132.cert_lemA) eqn:EA; [apply ceq_iff in EA; subst c; injection E as <-|].
    - exists r132.cert_lemA. rewrite r132.lemA_check.
      split; [apply eval_val|split; [reflexivity|apply ie_stem, TA]].
    - destruct (ceq c r132.cert_lemB) eqn:EB; [apply ceq_iff in EB; subst c; injection E as <-|discriminate E].
      exists r132.cert_lemB. rewrite r132.lemB_check.
      split; [apply eval_val|split; [reflexivity|apply ie_stem, TB]]. }
  pose proof r132.plus_comm_check as C.
  destruct (replayW_ok O_R5 HS O_R5_row2 O_R5_row0 lemAB HL r132.cert_comm) as [c' [E [K T]]];
    [rewrite C; reflexivity|].
  rewrite C in E, K. split; [exact T|]. exists c'. split; [exact E|].
  apply (ThmJ_intro_O O_R5 HT HS); [exact K|reflexivity].
Qed.

(** the lemma theorems occur in the expression as premises *)
Fixpoint occursT (c t : Combination) : bool :=
  ceq c t || match t with Lf => false | Sm a => occursT c a | Fk a b => occursT c a || occursT c b end.
Lemma lemmas_used : occursT (Sm thmJ_lemA) comm_built = true /\ occursT (Sm thmJ_lemB) comm_built = true.
Proof. split; vm_compute; reflexivity. Qed.

(** sizes: rule applications in the expressions, and the constructors *)
Fixpoint napps (e : Combination) : nat :=
  match e with Fk (Sm r) a => (if ceq r rule2J then 1 else if ceq r rule0J then 1 else 0) + napps a
  | Fk a b => napps a + napps b | _ => 0 end.
From Stdlib Require Import NArith.
Eval vm_compute in (r99.nrules r102.cert_x0', napps x0_built, r99.nrules r132.cert_comm, napps comm_built, r99.nsize rule2C, r99.nsize rule0C, r99.nsize ruleE2, r99.nsize ruleE0).

Definition r135_results := (chkS4_node, verd_node, chkS4_dich, gR2_eval, rule2C_ok, gR0_eval, rule0C_ok,
  ruleE2_ok, ruleE0_ok,
  (rule2J_decl_sound, rule0J_decl_sound, rule2J_typed, rule0J_typed, rule2J_type, rule0J_type,
   rule2J_eval, rule2J_no_value, rule0J_eval, rule2J_refuses, rule0J_refuses),
  (pairE_typed, pairE_eval, replayW_ok, replay_ok, forged_ThmJ_has_no_type),
  (O_R5_declares, O_R5_sound, O_R5_logically_sound, typed_ThmJ_expressions_are_theorems),
  (replay_R5, x_plus_0_built, lemmas_typed, plus_comm_built, lemmas_used)).
Print Assumptions r135_results.
