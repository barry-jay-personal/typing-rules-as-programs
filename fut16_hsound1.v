(** * Futamura probe 16, part B1: inversion with heights.

    [simpR_inv_g] of fut11_gsound.v, with the applications computed by the
    static, pair and unfold rules returned with their evaluation heights. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness functions updates fut_mix fut_mix_sound fut5_mix fut6_mix.
From BigStep Require Import fut6_sound1 fut6_sound2 fut7_opt.
From BigStep Require Import fut11_walk fut11_twalk fut11_gsound.
Set Default Proof Using "Type".

Local Opaque equal get_k1 read_Z rc rs shape_chk zshape_chk pair_comb.
Local Opaque zR pR iR kR simpR simp2R tri2 mixbR.
Local Transparent simpR.

Ltac splitev H := repeat match goal with H : eval (Fk (Fk ?a ?b) (Sm ?c)) ?v |- _ =>
  let w := fresh "w" in let H1 := fresh "Hs" in let H2 := fresh "Hs" in
  destruct (appl_inv _ _ _ _ H) as [w [H1 H2]]; clear H end.

Ltac other_close O H := eapply (O _ H); try reflexivity; try (intros; reflexivity); try eassumption;
  try (intros; congruence).

Lemma simpR_inv_h : forall R rec k q1 q2 g f w ja jb jc, evaln ja (simpR R @ rec) q1 -> evaln jb (q1 @ g) q2 ->
  evaln jc (q2 @ f) w -> ja < k -> jb < k -> jc < k ->
  (k1_of g = Lf /\ w = 'S2[g,f]) \/
  (exists a b c, g = 'K1 a /\ f = 'K1 b /\ r_static R = true /\ a <> self_apply /\ (exists j, evaln j (a @ b) c /\ j < k) /\ w = 'K1 c) \/
  (exists a b, g = 'K1 a /\ f = 'K1 b /\ (r_static R = false \/ a = self_apply) /\ w = 'S2['K1 a, 'K1 b]) \/
  (exists a j, g = 'K1 a /\ f = 'I /\ r_eta R = true /\ evaln j (rec @ a) w /\ j < k) \/
  (exists c s d j, g = 'K1 ('S2['I,'K1 c]) /\ f = pairv s /\ r_pair R = true /\ (exists j, evaln j (c @ s) d /\ j < k) /\
     evaln j (rec @ d) w /\ j < k) \/
  (exists b s c j, g = 'K1 (Z b) /\ f = pairv s /\ r_unfold R = true /\ (exists j, evaln j (b @ Z b) c /\ j < k) /\
     evaln j (rec @ 'S2['K1 c, pairv s]) w /\ j < k) \/
  (exists a, g = 'K1 a /\ k1_of f = Lf /\ (f = 'I -> r_eta R = false) /\
     (forall c s, a = 'S2['I,'K1 c] -> f = pairv s -> r_pair R = false) /\
     (forall b s, a = Z b -> f = pairv s -> r_unfold R = false) /\ w = 'S2['K1 a, f]).
Proof.
  intros R rec k q1 q2 g f w ja jb jc H1 H2 H3 Hk1 Hk2 Hk3.
  unfold simpR, simpN in H1.
  pose proof (get_k1_spec g) as Hg.
  destruct (kR_partial R (rec)) as [p0 Hp0].
  destruct g as [|u|[|a|x1 x2] y]; cbn [k1_of] in Hg.
  1,2,4,5: left; split; [reflexivity|]; crunchm; reflexivity.
  right.
  (* the conditions under which the node is left as it is *)
  assert (Other : forall P, kR R @ rec @r y @r f ==> P -> P = 'K1 ('S2['K1 y, f]) ->
            k1_of f = Lf -> (f = 'I -> r_eta R = false) ->
            (forall c s, y = 'S2['I,'K1 c] -> f = pairv s -> r_pair R = false) ->
            (forall b s, y = Z b -> f = pairv s -> r_unfold R = false) ->
            w = 'S2['K1 y, f]).
  { intros P HK -> Hk Hi Hp Hz. splitev HK. crunchm. reflexivity. }
  destruct (k1_of f) eqn:Ef.
  - (* f is not K1 *)
    destruct (combination_eq_dec f 'I) as [->|EI].
    + destruct (r_eta R) eqn:Ee.
      * pose proof (kR_other R (rec) y 'I _ eq_refl (iR_I R (rec) y Ee)) as HK. splitev HK.
        crunchm. unfold recapp in *. crunchm.
        right; right; left; do 2 eexists; split; [reflexivity|split; [reflexivity|split; [(reflexivity||assumption)|split; [eassumption|lia]]]].
      * assert (Hi : 'I = 'I -> r_eta R = false) by (intros; exact Ee).
        assert (Hp : forall c s, y = 'S2['I,'K1 c] -> 'I = pairv s -> r_pair R = false) by (intros c s _ F; discriminate F).
        assert (Hz : forall b s, y = Z b -> 'I = pairv s -> r_unfold R = false) by (intros b s _ F; discriminate F).
        pose proof (kR_other R (rec) y 'I _ eq_refl (iR_other R (rec) y 'I _ Hi
          (pR_other R (rec) y 'I _ Hp (zR_other R (rec) y 'I Hz)))) as HK.
        right; right; right; right; right; exists y; repeat split; try eassumption; try (intros; reflexivity). other_close Other HK.
    + assert (Hi : f = 'I -> r_eta R = false) by (intros E; destruct (EI E)).
      destruct (matchb pat_af (Fk y f)) eqn:Ea.
      * apply pat_af_iff in Ea as [c [s [-> ->]]].
        destruct (r_pair R) eqn:Ep.
        -- pose proof (kR_other R (rec) _ _ _ Ef (iR_other R (rec) _ _ _ Hi (pR_pair R (rec) c s Ep))) as HK.
           splitev HK. crunchm. unfold pairapp in *. crunchm.
           right; right; right; left; do 4 eexists.
           split; [reflexivity|split; [reflexivity|split; [(reflexivity||assumption)|split; [eexists; split; [eassumption|lia]|split; [eassumption|lia]]]]].
        -- assert (Hp : forall c' s', 'S2['I,'K1 c] = 'S2['I,'K1 c'] -> pairv s = pairv s' -> r_pair R = false) by (intros; exact Ep).
           assert (Hz : forall b s', 'S2['I,'K1 c] = Z b -> pairv s = pairv s' -> r_unfold R = false)
             by (intros b s' F; symmetry in F; destruct (Z_not_uncurry _ _ F)).
           pose proof (kR_other R (rec) _ _ _ Ef (iR_other R (rec) _ _ _ Hi
             (pR_other R (rec) _ _ _ Hp (zR_other R (rec) _ _ Hz)))) as HK.
           right; right; right; right; right; eexists; repeat split; first [eassumption|(intros; reflexivity)|other_close Other HK].
      * assert (Hp : forall c s, y = 'S2['I,'K1 c] -> f = pairv s -> r_pair R = false)
          by (intros c s E1 E2; destruct (not_af _ _ Ea c s E1 E2)).
        destruct (matchb pat_zf (Fk y f)) eqn:Ez.
        -- apply pat_zf_iff in Ez as [b [s [-> ->]]].
           destruct (r_unfold R) eqn:Eu.
           ++ pose proof (read_Z_eval (Z b)) as Hr; rewrite read_Z_Z in Hr.
              pose proof (kR_other R (rec) _ _ _ Ef (iR_other R (rec) _ _ _ Hi
                (pR_other R (rec) _ _ _ Hp (zR_z R (rec) b s Eu)))) as HK.
              splitev HK. crunchm. unfold zapp in *. crunchm.
              right; right; right; right; left; do 4 eexists.
              split; [reflexivity|split; [reflexivity|split; [(reflexivity||assumption)|split; [eexists; split; [eassumption|lia]|split; [eassumption|lia]]]]].
           ++ assert (Hz : forall b' s', Z b = Z b' -> pairv s = pairv s' -> r_unfold R = false) by (intros; exact Eu).
              pose proof (kR_other R (rec) _ _ _ Ef (iR_other R (rec) _ _ _ Hi
                (pR_other R (rec) _ _ _ Hp (zR_other R (rec) _ _ Hz)))) as HK.
              right; right; right; right; right; eexists; repeat split; first [eassumption|(intros; reflexivity)|other_close Other HK].
        -- assert (Hz : forall b s, y = Z b -> f = pairv s -> r_unfold R = false)
             by (intros b s E1 E2; destruct (not_zf _ _ Ez b s E1 E2)).
           pose proof (kR_other R (rec) _ _ _ Ef (iR_other R (rec) _ _ _ Hi
             (pR_other R (rec) _ _ _ Hp (zR_other R (rec) _ _ Hz)))) as HK.
           right; right; right; right; right; eexists; repeat split; first [eassumption|(intros; reflexivity)|other_close Other HK].
  - (* f = K1 b *)
    destruct f as [|fu|[|x|x1 x2] b]; cbn in Ef; try discriminate. injection Ef as <-.
    destruct (r_static R) eqn:Es; [destruct (combination_eq_dec y self_apply) as [->|E]|].
    + pose proof (kR_res R (rec) self_apply b (or_intror eq_refl)) as HK. splitev HK.
      crunchm. right; left; do 2 eexists; split; [reflexivity|split; [reflexivity|split; [right; reflexivity|reflexivity]]].
    + pose proof (kR_static R (rec) y b Es E) as HK. splitev HK.
      crunchm. unfold k1app in *. crunchm.
      left; do 3 eexists; split; [reflexivity|split; [reflexivity|split; [(reflexivity||assumption)|split; [exact E|split; [eexists; split; [eassumption|lia]|reflexivity]]]]].
    + pose proof (kR_res R (rec) y b (or_introl Es)) as HK. splitev HK.
      crunchm. right; left; do 2 eexists; split; [reflexivity|split; [reflexivity|split; [left; first [exact Es|reflexivity]|reflexivity]]].
  - destruct f as [|fu|[|x|x1 x2] b]; cbn in Ef; discriminate.
Qed.

