(** * Futamura probe 19, part C2: the untagging bwalk is an optimiser.

    [UWh k]: the relation of the untagging bwalk, where each application
    computed by a rule (static, pair, unfold, wait) is evaluated at a
    height of at most [k].  It records only what is needed for soundness:
    the side conditions under which a rule is tried are dropped.
    [uwalk_sound_h]: an evaluation of [uwalk R] of height [n <= k] lies in
    [UWh k].  [uw_ext]: every rewrite in [UWh k] keeps every application. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows functions updates fut_mix fut_mix_sound fut5_mix fut6_mix.
From BigStep Require Import fut6_sound1 fut6_sound2 fut7_opt fut8_crux.
From BigStep Require Import fut11_walk fut11_gsound fut11_cwalk fut11_csound fut16_lwalk fut16_hsound1.
From BigStep Require Import fut19_uwalk.
Set Default Proof Using "Type".

Local Opaque equal get_k1 get_tagged get_par get_l get_r get_u.

(** ** The tests compute their specifications *)

Lemma funcp_spec : forall x, funcp @ x ==> fun_car x.
Proof.
  intros x; unfold funcp, fun_car. pose proof (get_tagged_spec x) as HG.
  destruct (tag_of x) as [[c n]|] eqn:E.
  - apply tag_of_some in E; subst x.
    pose proof (get_l_fk c n) as Hl; pose proof (get_r_fk c n) as Hr.
    pose proof (get_par_spec fun_nm n) as Hp.
    destruct (par_of fun_nm n); cbn [opt] in Hp; ev2.
  - ev2.
Qed.

Lemma fun_car_some : forall x c, fun_car x = Sm c -> exists r, x = 'tagged[c, Fk fun_nm r].
Proof.
  intros x c H; unfold fun_car in H.
  destruct (tag_of x) as [[c' n]|] eqn:E; [|discriminate].
  destruct (par_of fun_nm n) as [r|] eqn:Ep; [|discriminate]. injection H as <-.
  apply tag_of_some in E; apply par_of_some in Ep; subst; eauto.
Qed.

Lemma fun_car_tagged : forall c r, fun_car ('tagged[c, Fk fun_nm r]) = Sm c.
Proof. intros c r; unfold fun_car; cbn [tag_of par_of]; destruct (combination_eq_dec fun_nm fun_nm); [reflexivity|congruence]. Qed.

Lemma fun_car_cases : forall x, fun_car x = Lf \/ exists c, fun_car x = Sm c.
Proof.
  intros x; unfold fun_car; destruct (tag_of x) as [[c n]|]; [|auto].
  destruct (par_of fun_nm n); eauto.
Qed.

Definition getM_fn (g : Combination) : Combination := right_of (stem_of (left_of (stem_of (left_of (right_of g))))).
Definition getN_fn (g : Combination) : Combination := right_of (right_of (stem_of (left_of (right_of g)))).

Lemma getM_spec : forall g, getM @ g ==> getM_fn g.
Proof.
  intros g; unfold getM, getM_fn.
  pose proof (get_r_spec g) as H1; pose proof (get_l_spec (right_of g)) as H2;
  pose proof (get_u_spec (left_of (right_of g))) as H3;
  pose proof (get_l_spec (stem_of (left_of (right_of g)))) as H4;
  pose proof (get_u_spec (left_of (stem_of (left_of (right_of g))))) as H5;
  pose proof (get_r_spec (stem_of (left_of (stem_of (left_of (right_of g)))))) as H6. ev2.
Qed.

Lemma getN_spec : forall g, getN @ g ==> getN_fn g.
Proof.
  intros g; unfold getN, getN_fn.
  pose proof (get_r_spec g) as H1; pose proof (get_l_spec (right_of g)) as H2;
  pose proof (get_u_spec (left_of (right_of g))) as H3;
  pose proof (get_r_spec (stem_of (left_of (right_of g)))) as H4;
  pose proof (get_r_spec (right_of (stem_of (left_of (right_of g))))) as H5. ev2.
Qed.

Lemma pat_gw_iff : forall g f, matchb pat_gw (Fk g f) = true <-> exists M N s, g = 'K1 ('wait[M,N]) /\ f = pairv s.
Proof.
  intros g f; split.
  - intros H; unfold pat_gw, pat_W in H; mdec.
    match goal with E : Fk g f = _ |- _ => injection E as -> -> end.
    do 3 eexists; split; [reflexivity|apply pat_f_sound; eassumption].
  - intros [M [N [s [-> ->]]]]; cbn [matchb pat_gw]; apply andb_true_intro; split; [|reflexivity].
    unfold pat_W; cbn [matchb]; rewrite !matchb_pexact_refl; reflexivity.
Qed.

Definition wt (g f : Combination) : Combination :=
  if matchb pat_gw (Fk g f) then
    (if combination_eq_dec (getM_fn g) self_apply then Lf else Sm (Fk (getM_fn g) (getN_fn g)))
  else Lf.

Local Opaque getM getN.

Lemma wshape_spec : forall t, wshape_chk @ t ==> (if matchb pat_gw t then 'K else 'KI).
Proof. exact (chk_spec pat_gw). Qed.
Local Opaque wshape_chk.

Lemma wtest_spec : forall g f, wtest @ g @r f ==> wt g f.
Proof.
  intros g f; unfold wtest, wt.
  pose proof (wshape_spec (Fk g f)) as Hs. pose proof (getM_spec g) as HM; pose proof (getN_spec g) as HN.
  pose proof (equal_bt' (getM_fn g) self_apply) as He.
  destruct (matchb pat_gw (Fk g f)); destruct (combination_eq_dec (getM_fn g) self_apply); ev2.
Qed.

Lemma wt_some : forall g f m, wt g f = Sm m ->
  exists M N s, g = 'K1 ('wait[M,N]) /\ f = pairv s /\ m = Fk M N.
Proof.
  intros g f m H; unfold wt in H.
  destruct (matchb pat_gw (Fk g f)) eqn:E; [|discriminate].
  destruct (combination_eq_dec (getM_fn g) self_apply); [discriminate|]. injection H as <-.
  apply pat_gw_iff in E as [M [N [s [-> ->]]]]. exists M, N, s; split; [reflexivity|split; reflexivity].
Qed.

Lemma wt_cases : forall g f, wt g f = Lf \/ exists m, wt g f = Sm m.
Proof. intros g f; unfold wt; destruct (matchb pat_gw (Fk g f)); [destruct combination_eq_dec|]; eauto. Qed.

Local Opaque funcp wtest.

(** ** Inversion of the new parts, with heights *)

Lemma ut_inv : forall rec k u v w ja jb, evaln ja (ut @ rec) u -> evaln jb (u @ v) w -> ja < k -> jb < k ->
  exists j, evaln j (rec @ strip v) w /\ j < k.
Proof.
  intros rec k u v w ja jb H1 H2 Hk1 Hk2; unfold ut in H1.
  pose proof (funcp_spec v) as Hf. unfold strip.
  destruct (fun_car_cases v) as [E|[c E]]; rewrite E in *; crunchm; finl.
Qed.

Definition selv (g f : Combination) : Combination :=
  match k1_of g with
  | Sm a => match fun_car f with
            | Sm c => Fk Lf c
            | _ => match fun_car a with Sm c => Fk 'K c | _ => wt g f end
            end
  | _ => Lf
  end.

Lemma sel_spec : forall g f, sel @ g @r f ==> selv g f.
Proof.
  intros g f; unfold sel, selv. pose proof (get_k1_spec g) as Hg.
  pose proof (funcp_spec f) as Hf; pose proof (wtest_spec g f) as Hw.
  destruct g as [|u|[|a|x1 x2] y]; cbn [k1_of] in *.
  1,2,4,5: ev2.
  pose proof (funcp_spec y) as Ha.
  destruct (fun_car_cases f) as [Ef|[c Ef]]; rewrite Ef in *;
    destruct (fun_car_cases y) as [Ea|[c' Ea]]; rewrite Ea in *;
    [destruct (wt_cases ('K1 y) f) as [Ew|[m Ew]]; rewrite Ew in *| | |]; ev2.
Qed.

Local Opaque ut simpR sel.

Lemma ts_inv : forall R rec k q1 q2 g f w ja jb jc, evaln ja (usimpR R @ rec) q1 -> evaln jb (q1 @ g) q2 ->
  evaln jc (q2 @ f) w -> ja < k -> jb < k -> jc < k ->
  (exists a c r j, g = 'K1 a /\ f = 'tagged[c, Fk fun_nm r] /\ evaln j (rec @ 'S2['K1 a, c]) w /\ j < k) \/
  (exists c r j, g = 'K1 ('tagged[c, Fk fun_nm r]) /\ evaln j (rec @ 'S2['K1 c, f]) w /\ j < k) \/
  (exists M N s p j1 j2, g = 'K1 ('wait[M,N]) /\ f = pairv s /\ evaln j1 (M @ N) p /\
     evaln j2 (rec @ 'S2['K1 p, f]) w /\ j1 < k /\ j2 < k) \/
  (exists u p1 p2 j0 j1 j2 j3, evaln j0 (ut @ rec) u /\ evaln j1 (simpR R @ u) p1 /\ evaln j2 (p1 @ g) p2 /\
     evaln j3 (p2 @ f) w /\ j0 < k /\ j1 < k /\ j2 < k /\ j3 < k).
Proof.
  intros R rec k q1 q2 g f w ja jb jc H1 H2 H3 Hk1 Hk2 Hk3.
  unfold usimpR, tsN in H1.
  pose proof (sel_spec g f) as Hs. unfold selv in Hs.
  destruct g as [|u|[|a|x1 x2] y]; cbn [k1_of] in Hs.
  1,2,4,5: destruct (app2_inv _ _ _ _ Hs) as [s1 [Hs1 Hs2]]; clear Hs; right; right; right; crunchm; finl.
  destruct (fun_car_cases f) as [Ef|[c Ef]]; rewrite Ef in Hs.
  all: destruct (app2_inv _ _ _ _ Hs) as [s1 [Hs1 Hs2]]; clear Hs.
  - destruct (fun_car_cases y) as [Ea|[c Ea]]; rewrite Ea in Hs2.
    + destruct (wt_cases ('K1 y) f) as [Ew|[m Ew]]; rewrite Ew in Hs2.
      * right; right; right; crunchm; finl.
      * destruct (wt_some _ _ _ Ew) as [M [N [s [E1 [-> ->]]]]]; injection E1 as ->.
        pose proof (get_l_fk M N); pose proof (get_r_fk M N).
        unfold wbr in *. right; right; left; crunchm; finl.
    + destruct (fun_car_some _ _ Ea) as [r ->].
      unfold ukbr, u1br in *. right; left; crunchm; finl.
  - destruct (fun_car_some _ _ Ef) as [r ->].
    unfold ukbr, u2br in *. left; crunchm; finl.
Qed.
