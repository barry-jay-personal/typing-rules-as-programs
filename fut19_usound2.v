(** * Futamura probe 19, part C3: the relation of the untagging bwalk. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows functions updates fut_mix fut_mix_sound fut5_mix fut6_mix.
From BigStep Require Import fut6_sound1 fut6_sound2 fut7_opt fut8_crux.
From BigStep Require Import fut11_walk fut11_gsound fut11_cwalk fut11_csound fut16_lwalk fut16_hsound1.
From BigStep Require Import fut19_uwalk fut19_usound.
Set Default Proof Using "Type".

Section H.
Variable k : nat.

(** The rules of [opt_statrec] (static, eta, pair, unfold), with eta, pair and
    unfold recursing on the stripped tree, and the three new rewrites. *)
Inductive UWh : Combination -> Combination -> Prop :=
| UWh_keep : forall v, UWh v v
| UWh_S : forall g f g' f' w, tag_of ('S2[g,f]) = None -> UWh g g' -> UWh f f' -> USWh g' f' w ->
    reservedb w = false -> UWh ('S2[g,f]) w
with USWh : Combination -> Combination -> Combination -> Prop :=
| USWh_no : forall g f, USWh g f ('S2[g,f])
| USWh_static : forall a b c, (exists j, j <= k /\ evaln j (a @ b) c) -> USWh ('K1 a) ('K1 b) ('K1 c)
| USWh_eta : forall a w, UWh (strip a) w -> USWh ('K1 a) 'I w
| USWh_pair : forall c s d w, (exists j, j <= k /\ evaln j (c @ s) d) -> UWh (strip d) w ->
    USWh ('K1 ('S2['I,'K1 c])) (pairv s) w
| USWh_unfold : forall b s c w, (exists j, j <= k /\ evaln j (b @ Z b) c) ->
    UWh (strip ('S2['K1 c, pairv s])) w -> USWh ('K1 (Z b)) (pairv s) w
| USWh_wait : forall M N s p w, (exists j, j <= k /\ evaln j (M @ N) p) ->
    UWh ('S2['K1 p, pairv s]) w -> USWh ('K1 ('wait[M,N])) (pairv s) w
| USWh_untagl : forall c r f w, UWh ('S2['K1 c, f]) w -> USWh ('K1 ('tagged[c, Fk fun_nm r])) f w
| USWh_untagr : forall a c r w, UWh ('S2['K1 a, c]) w -> USWh ('K1 a) ('tagged[c, Fk fun_nm r]) w.

Scheme UWh_ind2 := Induction for UWh Sort Prop
with USWh_ind2 := Induction for USWh Sort Prop.
End H.

(** ** Inversion of the untagging bwalk *)

Local Opaque equal get_k1 read_Z rc rs shape_chk zshape_chk pair_comb get_tagged resv.
Local Opaque zR pR iR kR simpR simp2R tri2 mixbR scR tcO chkT infer usimpR ut.
Local Opaque uwb.

Lemma uwalk_inv_Z : forall R k v w, evaln k (uwalk R @ v) w ->
  exists j1 j2 g, evaln j1 (uwb R @ uwalk R) g /\ evaln j2 (g @ v) w /\ j1 < k /\ j2 < k.
Proof.
  intros R k v w H; unfold uwalk, Z, self_apply, wait1 in *; crunchn; finl.
Qed.

Local Transparent uwb.
Local Opaque uwalk uscR.

Lemma uwb_inv : forall R k j1 j2 g v w, evaln j1 (uwb R @ uwalk R) g -> evaln j2 (g @ v) w -> j1 < k -> j2 < k ->
  w = v \/
  (exists g0 f0 p1 p2 ja jb jc, v = 'S2[g0,f0] /\ tag_of v = None /\ evaln ja (uscR R @ uwalk R) p1 /\
     evaln jb (p1 @ g0) p2 /\ evaln jc (p2 @ f0) w /\ ja < k /\ jb < k /\ jc < k).
Proof.
  intros R k j1 j2 g v w H1 H2 Hk1 Hk2; unfold uwb, cwbN, tkeep in H1.
  pose proof (get_tagged_spec v) as HG.
  destruct (tag_of v) as [[c n]|] eqn:E.
  - apply tag_of_some in E; subst v. crunchm; finl.
  - destruct v as [|u|[|g0|f0 f1] y]; crunchm; finl.
Qed.

Local Opaque uwb.
Local Transparent uscR.
Local Opaque usimp2R.

Lemma usc_inv : forall R rec k p1 p2 g f w ja jb jc, evaln ja (uscR R @ rec) p1 -> evaln jb (p1 @ g) p2 ->
  evaln jc (p2 @ f) w -> ja < k -> jb < k -> jc < k ->
  exists q1 q2 w0 j1 j2 j3, evaln j1 (usimp2R R @ rec) q1 /\ evaln j2 (q1 @ g) q2 /\ evaln j3 (q2 @ f) w0 /\
    j1 < k /\ j2 < k /\ j3 < k /\ ((reservedb w0 = false /\ w = w0) \/ w = 'S2[g,f]).
Proof.
  intros R rec k p1 p2 g f w ja jb jc H1 H2 H3 Hk1 Hk2 Hk3; unfold uscR, scN in H1.
  crunchm.
  all: do 6 eexists; split; [eassumption|split; [eassumption|split; [eassumption|split; [lia|split; [lia|split; [lia|]]]]]].
  all: first [right; reflexivity
             | left; split; [|reflexivity];
               match goal with Hr : evaln _ (resv @ ?X) Lf |- _ => exact (resv_Lf X (evaln_eval _ _ _ Hr)) end].
Qed.

Local Opaque uscR.
Local Transparent usimp2R.

Lemma usimp2_inv : forall R rec k p1 p2 g f w ja jb jc, evaln ja (usimp2R R @ rec) p1 -> evaln jb (p1 @ g) p2 ->
  evaln jc (p2 @ f) w -> ja < k -> jb < k -> jc < k ->
  exists g' f' q1 q2 j1 j2 j3 j4 j5, evaln j1 (rec @ g) g' /\ evaln j2 (rec @ f) f' /\
    evaln j3 (usimpR R @ rec) q1 /\ evaln j4 (q1 @ g') q2 /\ evaln j5 (q2 @ f') w /\
    j1 < k /\ j2 < k /\ j3 < k /\ j4 < k /\ j5 < k.
Proof.
  intros R rec k p1 p2 g f w ja jb jc H1 H2 H3 Hk1 Hk2 Hk3.
  unfold usimp2R, simp2N in H1. crunchm; finl.
Qed.

Local Opaque usimp2R.

Theorem uwalk_sound_h : forall R n k v w, n <= k -> evaln n (uwalk R @ v) w -> UWh k v w.
Proof.
  intros R; induction n as [n IH] using lt_wf_ind; intros k v w Hnk H.
  destruct (uwalk_inv_Z _ _ _ _ H) as [j1 [j2 [g [H1 [H2 [Hj1 Hj2]]]]]].
  destruct (uwb_inv R n _ _ _ _ _ H1 H2 Hj1 Hj2) as [->|S]; [apply UWh_keep|].
  destruct S as [g0 [f0 [p1 [p2 [ja [jb [jc [-> [Et [Ha [Hb [Hc [Hka [Hkb Hkc]]]]]]]]]]]]]].
  destruct (usc_inv R _ n _ _ _ _ _ _ _ _ Ha Hb Hc Hka Hkb Hkc)
    as [q1 [q2 [w0 [i1 [i2 [i3 [Q1 [Q2 [Q3 [Hi1 [Hi2 [Hi3 Hor]]]]]]]]]]]].
  destruct Hor as [[Hr ->]| ->]; [|apply UWh_keep].
  destruct (usimp2_inv R _ n _ _ _ _ _ _ _ _ Q1 Q2 Q3 Hi1 Hi2 Hi3)
    as [g' [f' [r1 [r2 [l1 [l2 [l3 [l4 [l5 [G [F [R1 [R2 [R3 [Hl1 [Hl2 [Hl3 [Hl4 Hl5]]]]]]]]]]]]]]]]]].
  apply UWh_S with g' f'; [exact Et|exact (IH l1 Hl1 k _ _ ltac:(lia) G)|exact (IH l2 Hl2 k _ _ ltac:(lia) F)| |exact Hr].
  destruct (ts_inv R _ n _ _ _ _ _ _ _ _ R1 R2 R3 Hl3 Hl4 Hl5)
    as [[a [c [r [j [-> [-> [Hj Hjk]]]]]]]|[[c [r [j [-> [Hj Hjk]]]]]|
       [[M [N [s [p [j1' [j2' [-> [-> [Hp [Hj [Hk1 Hk2]]]]]]]]]]]|
       [u [s1 [s2 [i0 [i1' [i2' [i3' [U0 [U1 [U2 [U3 [Hu0 [Hu1 [Hu2 Hu3]]]]]]]]]]]]]]]]].
  - apply USWh_untagr, (IH j Hjk k _ _ ltac:(lia) Hj).
  - apply USWh_untagl, (IH j Hjk k _ _ ltac:(lia) Hj).
  - eapply USWh_wait; [exists j1'; split; [lia|exact Hp]|exact (IH j2' Hk2 k _ _ ltac:(lia) Hj)].
  - destruct (simpR_inv_h R _ n _ _ _ _ _ _ _ _ U1 U2 U3 Hu1 Hu2 Hu3)
      as [[Hk ->]|[[a [b [c [-> [-> [Es [Ha' [[jh [Hjh Hjhk]] ->]]]]]]]]|[[a [b [-> [-> [Hr' ->]]]]]|[[a [j [-> [-> [Ee [Hj Hjk]]]]]]|
         [[c [s [d [j [-> [-> [Ep [[jh [Hjh Hjhk]] [Hj Hjk]]]]]]]]]|[[b [s [c [j [-> [-> [Eu [[jh [Hjh Hjhk]] [Hj Hjk]]]]]]]]]|
         [a [-> [Hk [HI [Ea [Ez ->]]]]]]]]]]]].
    + apply USWh_no.
    + apply USWh_static; exists jh; split; [lia|exact Hjh].
    + apply USWh_no.
    + destruct (ut_inv _ n _ _ _ _ _ U0 Hj Hu0 Hjk) as [j' [Hj' Hj'k]].
      apply USWh_eta, (IH j' Hj'k k _ _ ltac:(lia) Hj').
    + destruct (ut_inv _ n _ _ _ _ _ U0 Hj Hu0 Hjk) as [j' [Hj' Hj'k]].
      eapply USWh_pair; [exists jh; split; [lia|exact Hjh]|exact (IH j' Hj'k k _ _ ltac:(lia) Hj')].
    + destruct (ut_inv _ n _ _ _ _ _ U0 Hj Hu0 Hjk) as [j' [Hj' Hj'k]].
      eapply USWh_unfold; [exists jh; split; [lia|exact Hjh]|exact (IH j' Hj'k k _ _ ltac:(lia) Hj')].
    + apply USWh_no.
Qed.

(** ** Every rewrite keeps every application *)

Lemma same_apps_refl : forall v, same_apps v v. Proof. intros v d x; tauto. Qed.

Lemma same_apps_K1 : forall a a' f, same_apps a a' -> same_apps ('S2['K1 a, f]) ('S2['K1 a', f]).
Proof.
  intros a a' f Ha d x; split; intros H;
    destruct (s2_inv _ _ _ _ H) as [p [q [Hp [Hq Hx]]]]; inv_out Hp;
    apply eval_s; (eapply eval_appl; [apply eval_k|]); (eapply eval_appr; [exact Hq|]); apply Ha; exact Hx.
Qed.

Lemma same_apps_tagged : forall c n, same_apps ('tagged[c,n]) c.
Proof. intros c n d x; apply tagged_app_iff. Qed.

Lemma same_apps_strip : forall v, same_apps v (strip v).
Proof.
  intros v; unfold strip; destruct (fun_car_cases v) as [E|[c E]]; rewrite E; [apply same_apps_refl|].
  destruct (fun_car_some _ _ E) as [r ->]; apply same_apps_tagged.
Qed.

Lemma same_apps_wait : forall M N p, M @ N ==> p -> same_apps ('wait[M,N]) p.
Proof.
  intros M N p Hp d x; split; intros H.
  - apply wait_eval_inv in H. destruct (appl_inv _ _ _ _ H) as [q [Hq Hx]].
    pose proof (eval_deterministic _ _ Hq _ Hp) as ->; exact Hx.
  - apply wait_eval; eapply eval_appl; [exact Hp|exact H].
Qed.

Lemma same_apps_eta : forall a, same_apps ('S2['K1 a, 'I]) a.
Proof.
  intros a d x; split; intros H.
  - destruct (s2_inv _ _ _ _ H) as [p [q [Hp [Hq Hx]]]]; inv_out Hp.
    pose proof (eval_deterministic _ _ Hq _ (I_eval d)) as ->; exact Hx.
  - apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; [apply I_eval|exact H].
Qed.

Lemma same_apps_static : forall a b c, a @ b ==> c -> same_apps ('S2['K1 a, 'K1 b]) ('K1 c).
Proof.
  intros a b c Hab d x; split; intros H.
  - destruct (s2_inv _ _ _ _ H) as [p [q [Hp [Hq Hx]]]]; inv_out Hp; inv_out Hq.
    pose proof (eval_deterministic _ _ Hx _ Hab) as ->; constructor.
  - inv_out H. apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; [apply eval_k|exact Hab].
Qed.

Lemma same_apps_trans : forall u v w, same_apps u v -> same_apps v w -> same_apps u w.
Proof. intros u v w H1 H2 d x; rewrite (H1 d x); apply H2. Qed.

Theorem uw_ext : forall k v w, UWh k v w -> same_apps v w.
Proof.
  intros k.
  apply (UWh_ind2 k (fun v w _ => same_apps v w) (fun g f w _ => same_apps ('S2[g,f]) w)).
  - intros v; apply same_apps_refl.
  - intros g f g' f' w _ _ Hg _ Hf _ Hs _. eapply same_apps_trans; [apply same_apps_S2; eassumption|exact Hs].
  - intros g f; apply same_apps_refl.
  - intros a b c [j [_ Hj]]; apply same_apps_static, (evaln_eval _ _ _ Hj).
  - intros a w _ IH. eapply same_apps_trans; [apply same_apps_eta|].
    eapply same_apps_trans; [apply same_apps_strip|exact IH].
  - intros c s d w [j [_ Hj]] _ IH x v. rewrite (pair_rule_apps c s d x v (evaln_eval _ _ _ Hj)).
    revert x v; eapply same_apps_trans; [apply same_apps_strip|exact IH].
  - intros b s c w [j [_ Hj]] _ IH x v. rewrite (zpair_apps b s c x v (evaln_eval _ _ _ Hj)).
    revert x v; eapply same_apps_trans; [apply same_apps_strip|exact IH].
  - intros M N s p w [j [_ Hj]] _ IH. eapply same_apps_trans; [|exact IH].
    apply same_apps_K1, same_apps_wait, (evaln_eval _ _ _ Hj).
  - intros c r f w _ IH. eapply same_apps_trans; [|exact IH]. apply same_apps_K1, same_apps_tagged.
  - intros a c r w _ IH. eapply same_apps_trans; [|exact IH].
    apply same_apps_S2; [apply same_apps_refl|apply same_apps_tagged].
Qed.

Corollary uwalk_ext : forall R v w, uwalk R @ v ==> w -> same_apps v w.
Proof.
  intros R v w H; destruct (eval_evaln _ _ H) as [n Hn]; exact (uw_ext n v w (uwalk_sound_h R n n v w (le_n n) Hn)).
Qed.

Theorem uwalk_optimiser : forall R, optimiser (uwalk R).
Proof. intros R p q u v H; exact (uwalk_ext R p q H u v). Qed.
