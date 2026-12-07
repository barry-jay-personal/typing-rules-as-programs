(** * Step 82 (stage 1): codes of types, [code] and [decode].

    A type parameter is passed as a concrete code [code[A]]:

      code label[n]   = Fk (Fk Lf Lf) n             (n concrete)
      code label[n]   = Fk (Fk Lf K) (code n)        (n not concrete)
      code Lf         = Lf
      code (Sm u)     = Sm (code u)
      code (Fk u v)   = Fk (Sm (code u)) (code v)      (Fk u v not a label)

    [decode] is its syntactic inverse.  This is the quotation [q] of probe
    81 with a clause for labels in front ([absty n = Fk (Fk Lf Lf) n]
    there).  Since src_type42 a name may be any tree.  A concrete name is
    kept as it is; any other name is coded in turn, so [code A] is concrete
    for every [A], and so it is its own type ([code_self_typed]). *)

From BigStep Require Import tree typing.
From Stdlib Require Import String Bool Lia.
Open Scope string_scope.
Set Default Proof Using "Type".

Fixpoint code (t : Combination) : Combination :=
  match t with
  | Lf => Lf
  | Sm u => Sm (code u)
  | Fk u v =>
      match label_of (Fk u v) with
      | Some n => if concreteb n then Fk (Fk Lf Lf) n
                  else Fk (Fk Lf 'K) (match v with Fk _ m => code m | _ => Lf end)
      | None => Fk (Sm (code u)) (code v)
      end
  end.

Fixpoint decode (T : Combination) : option Combination :=
  match T with
  | Lf => Some Lf
  | Sm U => option_map Sm (decode U)
  | Fk (Fk Lf Lf) n => if concreteb n then Some ('label[n]) else None
  | Fk (Fk Lf (Sm Lf)) m =>
      match decode m with
      | Some n => if concreteb n then None else Some ('label[n])
      | None => None
      end
  | Fk (Sm A) B =>
      match decode A, decode B with
      | Some a, Some b =>
          match label_of (Fk a b) with Some _ => None | None => Some (Fk a b) end
      | _, _ => None
      end
  | _ => None
  end.

Lemma code_label : forall n, concreteb n = true -> code ('label[n]) = Fk (Fk Lf Lf) n.
Proof. intros n H; cbn [code label_of]; rewrite H; reflexivity. Qed.

Lemma code_label_coded : forall n, concreteb n = false -> code ('label[n]) = Fk (Fk Lf 'K) (code n).
Proof. intros n H; cbn [code label_of]; rewrite H; reflexivity. Qed.

Lemma code_plain : forall u v, label_of (Fk u v) = None -> code (Fk u v) = Fk (Sm (code u)) (code v).
Proof. intros u v H; cbn [code]; rewrite H; reflexivity. Qed.

(** [decode] inverts [code]. *)
Theorem decode_code : forall A, decode (code A) = Some A.
Proof.
  induction A as [|u IH|u IHu v IHv]; cbn [code]; [reflexivity|cbn; rewrite IH; reflexivity|].
  destruct (label_of (Fk u v)) as [n|] eqn:E.
  - apply label_of_some in E; inversion E; subst.
    destruct (concreteb n) eqn:Hn; cbn [decode]; rewrite ?Hn; [reflexivity|].
    rewrite (code_plain Lf n eq_refl) in IHv. cbn [decode] in IHv.
    destruct (decode (code n)) as [m|] eqn:Em; cbn in IHv; [|discriminate].
    inversion IHv; subst; rewrite Hn; reflexivity.
  - cbn [decode]; rewrite IHu, IHv, E; reflexivity.
Qed.

Theorem code_inj : forall A B, code A = code B -> A = B.
Proof.
  intros A B H; assert (E : Some A = Some B) by (rewrite <- (decode_code A), <- (decode_code B), H; reflexivity).
  inversion E; reflexivity.
Qed.

(** [code] inverts [decode] where [decode] succeeds. *)
Theorem code_decode : forall T A, decode T = Some A -> code A = T.
Proof.
  induction T as [|U IH|X IHX B IHB]; intros A H; cbn [decode] in H.
  - inversion H; reflexivity.
  - destruct (decode U) as [u|] eqn:E; inversion H; subst; cbn; f_equal; apply IH; reflexivity.
  - destruct X as [|A'|X1 X2]; try discriminate.
    + destruct (decode A') as [a|] eqn:EA; [|discriminate].
      destruct (decode B) as [b|] eqn:EB; [|discriminate].
      destruct (label_of (Fk a b)) eqn:EL; inversion H; subst.
      rewrite code_plain by exact EL. f_equal; [f_equal|apply IHB; reflexivity].
      assert (HX := IHX (Sm a)); cbn in HX; rewrite EA in HX; specialize (HX eq_refl); injection HX; auto.
    + destruct X1; try discriminate; destruct X2 as [|x|]; try discriminate.
      * destruct (concreteb B) eqn:HB; inversion H; subst. apply code_label, HB.
      * destruct x; try discriminate.
        destruct (decode B) as [n|] eqn:EB; [|discriminate].
        destruct (concreteb n) eqn:Hn; inversion H; subst.
        rewrite code_label_coded by exact Hn. f_equal. apply IHB; reflexivity.
Qed.

(** Codes contain no labels: [code A] is concrete. *)
Lemma code_not_K1 : forall t n, code t <> Fk Lf n.
Proof.
  intros [|u|u v] n H; cbn [code] in H; try discriminate.
  destruct (label_of (Fk u v)) as [m|]; [destruct (concreteb m)|]; discriminate.
Qed.

Lemma label_pair_K1 : forall x y, label_pair x y = true -> exists m, y = Fk Lf m.
Proof. intros [|[|[| |]|]|] [| |[| |] m] H; try discriminate; eauto. Qed.

Theorem code_concrete : forall A, concreteb (code A) = true.
Proof.
  induction A as [|u IH|u IHu v IHv]; [reflexivity|exact IH|].
  destruct (label_of (Fk u v)) as [n|] eqn:E.
  - apply label_of_some in E; inversion E; subst.
    destruct (concreteb n) eqn:Hn.
    + rewrite code_label by exact Hn.
      change (negb (label_pair (Fk Lf Lf) n) && concreteb (Fk Lf Lf) && concreteb n = true).
      rewrite Hn; reflexivity.
    + rewrite code_label_coded by exact Hn.
      rewrite (code_plain Lf n eq_refl) in IHv. cbn [concreteb] in IHv.
      apply andb_prop in IHv as [_ Hc].
      change (negb (label_pair (Fk Lf 'K) (code n)) && concreteb (Fk Lf 'K) && concreteb (code n) = true).
      rewrite Hc; reflexivity.
  - rewrite code_plain by exact E.
    change (negb (label_pair (Sm (code u)) (code v)) && concreteb (code u) && concreteb (code v) = true).
    rewrite IHu, IHv.
    destruct (label_pair (Sm (code u)) (code v)) eqn:EL; [|reflexivity].
    exfalso; destruct (label_pair_K1 _ _ EL) as [m Ev].
    exact (code_not_K1 v m Ev).
Qed.

(** A tree that decodes is a code, so it is concrete. *)
Lemma decode_concrete : forall T A, decode T = Some A -> concreteb T = true.
Proof. intros T A H; rewrite <- (code_decode T A H); apply code_concrete. Qed.

(** Codes are self-typed. *)
Theorem code_self_typed : forall O A, infer O @ code A ==> Sm (code A).
Proof. intros O A; apply concrete_is_self_typed, code_concrete. Qed.

(** ** [code] and [decode] as programs *)

Local Opaque get_label label_tst is_concrete.

Definition code_body : Combination := Eval cbn -[get_label is_concrete] in to_tree
  (star "rec" (star "t"
    (''triage[Val Lf,
              star "u" (Val Lf @@ (Ref "rec" @@ Ref "u")),
              star "u" (star "v"
                (''triage[Val Lf @@ (Val Lf @@ (Ref "rec" @@ Ref "u")) @@ (Ref "rec" @@ Ref "v"),
                          star "n" (op is_concrete @@ Ref "n" @@ (Val Lf @@ Val (Fk Lf Lf) @@ Ref "n")
                                      @@ (Val Lf @@ Val (Fk Lf 'K) @@ (Ref "rec" @@ Ref "n"))),
                          Val ('K1 ('K1 Lf))]
                   @@ (op get_label @@ (Val Lf @@ Ref "u" @@ Ref "v"))))]
       @@ Ref "t"))).

Definition code_p : Combination := Z code_body.

Lemma code_p_eval_size : forall k t, tree_size t <= k -> code_p @ t ==> code t.
Proof.
  induction k as [|k IH]; intros t Hk; [destruct t; cbn in Hk; lia|].
  unfold code_p; apply Z_unfold; fold code_p; unfold code_body.
  destruct t as [|u|u v]; cbn [tree_size] in Hk.
  - evaluate.
  - assert (IHu : code_p @ u ==> code u) by (apply IH; lia).
    cbn [code]; evaluate2; repeat first [exact IHu|progress evaluate2].
  - assert (IHu : code_p @ u ==> code u) by (apply IH; lia).
    assert (IHv : code_p @ v ==> code v) by (apply IH; lia).
    pose proof (get_label_spec (Fk u v)) as HL.
    destruct (label_of (Fk u v)) as [n|] eqn:E; cbn [opt] in HL.
    + pose proof E as E'; apply label_of_some in E'; inversion E'; subst.
      assert (IHn : code_p @ n ==> code n) by (cbn [tree_size] in Hk; apply IH; lia).
      pose proof (is_concrete_bt n) as Hc.
      destruct (concreteb n) eqn:Hn; cbn [bt] in Hc;
        [rewrite code_label by exact Hn|rewrite code_label_coded by exact Hn];
        evaluate2; repeat first [exact IHu|exact IHv|exact IHn|exact HL|exact Hc|progress evaluate2].
    + rewrite code_plain by exact E.
      evaluate2; repeat first [exact IHu|exact IHv|exact HL|progress evaluate2].
Qed.

Theorem code_p_eval : forall t, code_p @ t ==> code t.
Proof. intros t; apply (code_p_eval_size (tree_size t)); constructor. Qed.

Definition decode_body : Combination := Eval cbn -[label_tst is_concrete] in to_tree
  (star "rec" (star "T"
    (''triage[Val (Sm Lf),
              star "U" (''onStem1 (star "u" (Val Lf @@ (Val Lf @@ Ref "u"))) @@ (Ref "rec" @@ Ref "U")),
              star "A" (star "B" (star "dB"
                (''triage[Val Lf,
                          star "A1" (''onStem1 (star "a" (''onStem1 (star "b"
                                (op label_tst @@ Ref "a" @@ Ref "b" @@ Val Lf
                                   @@ (Val Lf @@ (Val Lf @@ Ref "a" @@ Ref "b"))))
                              @@ Ref "dB"))
                            @@ (Ref "rec" @@ Ref "A1")),
                          star "X1" (star "X2"
                            (''triage[''triage[star "b" (op is_concrete @@ Ref "b"
                                                 @@ (Val Lf @@ (Val Lf @@ (Val Lf @@ Val 'K) @@ (Val 'K @@ Ref "b")))
                                                 @@ Val Lf),
                                               star "x" (Val 'K @@ (''triage[''onStem1 (star "m" (op is_concrete @@ Ref "m" @@ Val Lf
                                                                     @@ (Val Lf @@ (Val Lf @@ (Val Lf @@ Val 'K) @@ (Val 'K @@ Ref "m")))))
                                                                    @@ Ref "dB",
                                                                  Val ('K1 Lf), Val ('K1 ('K1 Lf))] @@ Ref "x")),
                                               Val ('K1 ('K1 ('K1 Lf)))],
                                      Val ('K1 ('K1 ('K1 Lf))), Val ('K1 ('K1 ('K1 ('K1 Lf))))]
                               @@ Ref "X1" @@ Ref "X2" @@ Ref "B"))]
                   @@ Ref "A") @@ (Ref "rec" @@ Ref "B")))]
       @@ Ref "T"))).

Definition decode_p : Combination := Z decode_body.

Lemma decode_Fk_Sm : forall A B, decode (Fk (Sm A) B) =
  match decode A, decode B with
  | Some a, Some b => match label_of (Fk a b) with Some _ => None | None => Some (Fk a b) end
  | _, _ => None
  end.
Proof. reflexivity. Qed.

Lemma decode_p_eval_size : forall k T, tree_size T <= k -> decode_p @ T ==> opt (decode T).
Proof.
  induction k as [|k IH]; intros T Hk; [destruct T; cbn in Hk; lia|].
  unfold decode_p; apply Z_unfold; fold decode_p; unfold decode_body.
  destruct T as [|U|A B]; cbn [tree_size] in Hk.
  - evaluate.
  - assert (HU : decode_p @ U ==> opt (decode U)) by (apply IH; lia).
    cbn [decode]; destruct (decode U) as [u|]; cbn [opt option_map] in *;
      evaluate2; first [exact HU|evaluate2].
  - assert (HB : decode_p @ B ==> opt (decode B)) by (apply IH; lia).
    pose proof (is_concrete_bt B) as HcB.
    destruct A as [|A1|X1 X2].
    + cbn [decode].
      destruct (concreteb B); cbn [bt] in HcB;
      destruct (decode B) as [m|]; cbn [opt] in HB;
        try (pose proof (is_concrete_bt m) as Hcm; destruct (concreteb m); cbn [bt] in Hcm);
        evaluate2; repeat first [exact HB|exact HcB|exact Hcm|progress evaluate2].
    + cbn [tree_size] in Hk.
      assert (HA : decode_p @ A1 ==> opt (decode A1)) by (apply IH; lia).
      rewrite decode_Fk_Sm.
      destruct (concreteb B); cbn [bt] in HcB;
      destruct (decode B) as [b|] eqn:EdB; cbn [opt] in HB;
        try (pose proof (is_concrete_bt b) as Hcm; destruct (concreteb b); cbn [bt] in Hcm);
      destruct (decode A1) as [a|]; cbn [opt] in *;
        try (pose proof (label_tst_spec a b) as HL; rewrite label_pair_of in HL;
             destruct (label_of (Fk a b)); cbn [bt opt] in * );
        try (destruct (label_test_spec2 a Lf) as [w [Hw _]]);
        split2; evaluate2; repeat first [eassumption | progress evaluate2].
    + destruct X1 as [|x|x1 x2]; [destruct X2 as [|[|y|y1 y2]|x1 x2]|..]; cbn [decode];
      destruct (concreteb B) eqn:EcB; cbn [bt] in HcB;
      destruct (decode B) as [m|]; cbn [opt] in HB |- *;
        try (pose proof (is_concrete_bt m) as Hcm; destruct (concreteb m); cbn [bt] in Hcm);
        cbn [opt option_map] in *;
        evaluate2; repeat first [exact HB|exact HcB|exact Hcm|progress evaluate2].
Qed.

Theorem decode_p_eval : forall T, decode_p @ T ==> opt (decode T).
Proof. intros T; apply (decode_p_eval_size (tree_size T)); constructor. Qed.

(** Round trip through the programs. *)
Corollary decode_p_code : forall A, decode_p @ code A ==> Sm A.
Proof. intros A; pose proof (decode_p_eval (code A)) as H; rewrite decode_code in H; exact H. Qed.
