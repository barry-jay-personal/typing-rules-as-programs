(** * Futamura probe 19, part C1: the untagging bwalk.

    [uwalk R] is the light bwalk [opt_statrec R] of probe 16 with three more
    rewrites of a fork [S2[K1 a, f]] (once its branches are walked), tried
    in this order before the rules [R]:

      untag-right  f = lam[c,A,B]                       bwalk S2[K1 a, c]
      untag-left   a = lam[c,A,B]                       bwalk S2[K1 c, f]
      wait         a = wait[M,N], M <> self_apply,
                   f = pairv s, M @ N => p              bwalk S2[K1 p, f]

    Here [lam[c,A,B]] is any tag [tagged[c, Fk fun_nm r]] of a function
    type.  As in [opt_statrec], tags are kept, triages are kept, and a fork's
    rewrite is kept only if it is not reserved. *)

From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing functions rows fut_mix fut5_mix fut6_mix fut11_walk fut11_cwalk fut16_lwalk.
Open Scope string_scope.
Set Default Proof Using "Type".

(** ** Tests *)

(** [funcp @ x ==> Sm c] when [x = tagged[c, Fk fun_nm r]], else [Lf]. *)
Definition funcp : Combination := Eval cbn -[get_tagged get_par get_l get_r fun_nm] in to_tree
  (star "x" (''triage[Val Lf,
     star "p" (''triage[Val Lf, star "r" (Val Lf @@ (op get_l @@ Ref "p")), Val ('K1 ('K1 Lf))]
                 @@ (op (get_par fun_nm) @@ (op get_r @@ Ref "p"))),
     Val ('K1 ('K1 Lf))] @@ (op get_tagged @@ Ref "x"))).

Definition fun_car (x : Combination) : Combination :=
  match tag_of x with
  | Some (c, n) => match par_of fun_nm n with Some _ => Sm c | None => Lf end
  | None => Lf
  end.

(** The pattern of [Fk (K1 wait[M,N]) (pairv s)]. *)
Definition pat_W : pat := PFk (PSm (PFk (PSm (PFk PLf PAny)) (PFk PLf PAny))) (pexact 'I).
Definition pat_gw : pat := PFk (PFk PLf pat_W) pat_f.
Definition wshape_chk : Combination := Eval cbv in chkc pat_gw.

(** [getM (K1 wait[M,N]) = M], [getN (K1 wait[M,N]) = N]. *)
Definition getM : Combination := Eval cbn -[get_l get_r get_u] in to_tree
  (star "g" (op get_r @@ (op get_u @@ (op get_l @@ (op get_u @@ (op get_l @@ (op get_r @@ Ref "g"))))))).
Definition getN : Combination := Eval cbn -[get_l get_r get_u] in to_tree
  (star "g" (op get_r @@ (op get_r @@ (op get_u @@ (op get_l @@ (op get_r @@ Ref "g")))))).

(** [wtest @ g @ f ==> Sm (Fk M N)] when [g = K1 wait[M,N]], [M <> self_apply]
    and [f = pairv s]; else [Lf]. *)
Definition wtest : Combination := Eval cbn -[wshape_chk equal getM getN] in to_tree
  (star "g" (star "f" (op wshape_chk @@ (Val Lf @@ Ref "g" @@ Ref "f")
     @@ (op equal @@ (op getM @@ Ref "g") @@ Val self_apply @@ Val Lf
           @@ (Val Lf @@ (Val Lf @@ (op getM @@ Ref "g") @@ (op getN @@ Ref "g"))))
     @@ Val Lf))).

(** ** The branches, each awaiting [rec], [g] and [f] *)

Definition u2br : Combination := Eval cbv in to_tree
  (star "c" (star "rec" (star "g" (star "f" (Ref "rec" @@ ''S2[Ref "g", Ref "c"]))))).
Definition u1br : Combination := Eval cbv in to_tree
  (star "c" (star "rec" (star "g" (star "f" (Ref "rec" @@ ''S2[''K1 (Ref "c"), Ref "f"]))))).
Definition wbr : Combination := Eval cbn -[get_l get_r] in to_tree
  (star "mn" (star "rec" (star "g" (star "f"
    (Ref "rec" @@ ''S2[''K1 ((op get_l @@ Ref "mn") @@ (op get_r @@ Ref "mn")), Ref "f"]))))).

(** [ut @ rec @ v = rec @ strip v]: a function [lam[c,A,B]] is replaced
    by its carrier [c] before it is walked.  The rules [R] (eta, pair,
    unfold) recurse through [ut @ rec]. *)
Definition ut : Combination := Eval cbn -[funcp] in to_tree
  (star "rec" (star "v" (Ref "rec" @@ (''triage[Ref "v", star "c" (Ref "c"), Val Lf] @@ (op funcp @@ Ref "v"))))).

Definition strip (v : Combination) : Combination := match fun_car v with Sm c => c | _ => v end.

(** The selector: [sel @ g @ f] is [Fk Lf c] (untag-right), [Fk K c]
    (untag-left), [Sm (Fk M N)] (wait) or [Lf] (fall back to the rules). *)
Definition sel : Combination := Eval cbn -[funcp wtest get_k1 get_r] in to_tree
  (star "g" (star "f"
    (''triage[Val Lf,
              star "a" (''triage[''triage[op wtest @@ Ref "g" @@ Ref "f",
                                          star "c" (Val Lf @@ Val 'K @@ Ref "c"), Val Lf]
                                   @@ (op funcp @@ Ref "a"),
                                 star "c" (Val Lf @@ Val Lf @@ Ref "c"), Val Lf]
                          @@ (op funcp @@ Ref "f")),
              Val Lf] @@ (op get_k1 @@ Ref "g")))).

(** [ukbr @ Lf @ c = u2br @ c], [ukbr @ K @ c = u1br @ c]. *)
Definition ukbr : Combination := Eval cbn -[u2br u1br] in to_tree
  (star "k" (star "c" ((''triage[op u2br, star "z" (op u1br), Val Lf] @@ Ref "k") @@ Ref "c"))).

(** The fork handler: the three new rewrites, else [sp] recursing through [ut]. *)
Definition tsN (sp : Combination) : Combination := Eval cbn -[sel wbr ukbr ut] in to_tree
  (star "rec" (star "g" (star "f"
    ((''triage[star "rec2" (star "g2" (star "f2" (op sp @@ (op ut @@ Ref "rec2") @@ Ref "g2" @@ Ref "f2"))),
               op wbr, op ukbr] @@ (op sel @@ Ref "g" @@ Ref "f"))
     @@ Ref "rec" @@ Ref "g" @@ Ref "f")))).

(** Order: if [g = K1 a]: first untag-right (on [f]), then untag-left (on
    [a]), then wait, then [sp].  If [g] is not [K1 _]: [sp]. *)
Definition usimpR (R : rules) : Combination := tsN (simpR R).
Definition usimp2R (R : rules) : Combination := simp2N (usimpR R).
Definition uscR (R : rules) : Combination := scN (usimp2R R).
Definition uwb (R : rules) : Combination := cwbN (uscR R) tkeep.
Definition uwalk (R : rules) : Combination := Z (uwb R).

Theorem uwalk_concrete : forall R, concreteb (uwalk R) = true.
Proof. intros [[|] [|] [|] [|]]; vm_compute; reflexivity. Qed.
