(** * r99 (2026-12-04): certificates for chkS, built by Rocq functions.
    A proof under construction is a pair (certificate, judgement); each
    builder produces the certificate of one rule and the judgement it
    proves, so chains are assembled without running the checker.  The
    checker (r98's chkS) then checks the finished certificate by vm_compute.
    - tinf s M: a TotJ certificate for M at s, by the shape of M.
    - norm k s e: a certificate of e = e' at s, e' a normal form: compositions
      right-nested, pairs distributed, projections of pairs taken, constant
      maps absorbed, maps of sort U replaced by K1 Lf, and the recursors
      unfolded at constructor arguments.  It is symbolic evaluation; nothing
      here needs to be proved, since the checker decides every certificate.
    Examples: x = x + 0 (r92's plus0T), the instance at 1, not (not b) = b by
    boolean case, and refusals. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness booleans department.
From BigStep Require lists identifiers functions.
From Meta Require m19.
From Reflect Require Import r1 r92 r97 r98.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.

(** ** Builders *)
Definition pf : Type := (Combination * Combination)%type.
Definition crt (p : pf) : Combination := fst p.
Definition jdg (p : pf) : Combination := snd p.
(* fields of EqJ s f g and TotJ s M s2: second, third, fourth *)
Definition j1 (J : Combination) : Combination := Lo (Ro J).
Definition j2 (J : Combination) : Combination := Lo (Ro (Ro J)).
Definition j3 (J : Combination) : Combination := Ro (Ro (Ro J)).
Definition lhs (p : pf) := j2 (jdg p).
Definition rhs (p : pf) := j3 (jdg p).

Fixpoint tup (xs : list Combination) : Combination := match xs with [] => Lf | x :: ys => Fk x (tup ys) end.
Definition rl (n : nat) (ps : list Combination) (c1 c2 : Combination) : Combination :=
  Fk (Sm (tg n)) (Fk (tup ps) (Fk c1 c2)).

Definition p_refl s f : pf := (rl 0 [s; f] Lf Lf, EqJ s f f).
Definition p_sym (p : pf) : pf := let J := jdg p in (rl 1 [j1 J; j2 J; j3 J] (crt p) Lf, EqJ (j1 J) (j3 J) (j2 J)).
Definition p_trans (p q : pf) : pf :=
  let J := jdg p in (rl 2 [j1 J; j2 J; j3 J; j3 (jdg q)] (crt p) (crt q), EqJ (j1 J) (j2 J) (j3 (jdg q))).
Definition p_congSL u (p : pf) : pf := let J := jdg p in
  (rl 3 [j1 J; j2 J; j3 J; u] (crt p) Lf, EqJ (j1 J) ('S2[j2 J, u]) ('S2[j3 J, u])).
Definition p_congSR u (p : pf) : pf := let J := jdg p in
  (rl 4 [j1 J; u; j2 J; j3 J] (crt p) Lf, EqJ (j1 J) ('S2[u, j2 J]) ('S2[u, j3 J])).
Definition p_pre (p t : pf) : pf := let J := jdg p in let T := jdg t in
  (rl 5 [j1 T; j2 T; j1 J; j2 J; j3 J] (crt p) (crt t), EqJ (j1 T) (comp (j2 J) (j2 T)) (comp (j3 J) (j2 T))).
Definition p_law0 s a : pf := (rl 6 [s; a] Lf Lf, EqJ s (comp a 'I) a).
Definition p_law1 s a : pf := (rl 7 [s; a] Lf Lf, EqJ s (comp 'I a) a).
Definition p_assoc s f g h : pf := (rl 8 [s; f; g; h] Lf Lf, EqJ s (comp (comp f g) h) (comp f (comp g h))).
Definition p_sdist s u v M : pf := (rl 9 [s; u; v; M] Lf Lf, EqJ s (comp ('S2[u, v]) M) ('S2[comp u M, comp v M])).
Definition p_kabs c (t : pf) : pf := let T := jdg t in
  (rl 10 [j1 T; j3 T; c; j2 T] (crt t) Lf, EqJ (j1 T) (comp ('K1 c) (j2 T)) ('K1 c)).
Definition p_fstpr f (t : pf) : pf := let T := jdg t in
  (rl 11 [j1 T; j3 T; f; j2 T] (crt t) Lf, EqJ (j1 T) (comp 'fst (pr f (j2 T))) f).
Definition p_sndpr g (t : pf) : pf := let T := jdg t in
  (rl 12 [j1 T; j3 T; j2 T; g] (crt t) Lf, EqJ (j1 T) (comp 'snd (pr (j2 T) g)) g).
Definition p_etapr (t : pf) : pf := let T := jdg t in
  (rl 13 [j1 T; Lo (j3 T); Ro (j3 T); j2 T] (crt t) Lf, EqJ (j1 T) (pr (comp 'fst (j2 T)) (comp 'snd (j2 T))) (j2 T)).
Definition p_unitK (t : pf) : pf := let T := jdg t in (rl 14 [j1 T; j2 T] (crt t) Lf, EqJ (j1 T) (j2 T) ('K1 Lf)).
Definition p_recN0 p b h : pf := (rl 15 [p; b; h] Lf Lf, EqJ p (comp (recN b h) (at0 zero)) b).
Definition p_recNS p b h : pf := (rl 16 [p; b; h] Lf Lf, EqJ (Fk sN p) (comp (recN b h) stepNm) (comp h (withI (recN b h)))).
Definition p_bcT p G H : pf := (rl 17 [p; G; H] Lf Lf, EqJ p (comp (bcase G H) (at0 tt)) G).
Definition p_bcF p G H : pf := (rl 18 [p; G; H] Lf Lf, EqJ p (comp (bcase G H) (at0 ff)) H).
Definition p_recTS u s : pf := (rl 19 [u; s] Lf Lf, EqJ sN (comp (recT u s) m19.sucp) ('S2[s, recT u s])).
Definition compL (e : Combination) : Combination := match e with Fk (Sm (Fk Lf f)) _ => f | _ => Lf end.
Definition p_indT (ps p0 : pf) : pf := let f := compL (j2 (jdg ps)) in let s := match j3 (jdg ps) with Fk (Sm s) _ => s | _ => Lf end in
  let u := Ro (Ro (Ro (jdg p0))) in
  (rl 34 [f; s; u] (crt ps) (crt p0), EqJ sN f (recT u s)).
Definition p_indN (pb ps : pf) : pf := let J := jdg pb in let f := compL (j2 J) in let h := compL (j3 (jdg ps)) in
  (rl 20 [j1 J; f; j3 J; h] (crt pb) (crt ps), EqJ (Fk sN (j1 J)) f (recN (j3 J) h)).
Definition p_bcase (pt pf' : pf) : pf := let J := jdg pt in let f := compL (j2 J) in
  (rl 21 [j1 J; f; j3 J; j3 (jdg pf')] (crt pt) (crt pf'), EqJ (Fk sB (j1 J)) f (bcase (j3 J) (j3 (jdg pf')))).
Definition p_run (d : nat) f a : pf :=
  (Fk Lf (Fk (tup [f; a]) Lf), match runp d (f @ a) with Some v => EvJ f a v | None => Lf end).

Definition t_I s : pf := (rl 22 [s] Lf Lf, TotJ s 'I s).
Definition t_fst s1 s2 : pf := (rl 23 [s1; s2] Lf Lf, TotJ (Fk s1 s2) 'fst s1).
Definition t_snd s1 s2 : pf := (rl 24 [s1; s2] Lf Lf, TotJ (Fk s1 s2) 'snd s2).
Definition t_comp (t1 t2 : pf) : pf := let T1 := jdg t1 in let T2 := jdg t2 in
  (rl 25 [j1 T2; j1 T1; j3 T1; j2 T1; j2 T2] (crt t1) (crt t2), TotJ (j1 T2) (comp (j2 T1) (j2 T2)) (j3 T1)).
Definition t_pr (t1 t2 : pf) : pf := let T1 := jdg t1 in let T2 := jdg t2 in
  (rl 26 [j1 T1; j3 T1; j3 T2; j2 T1; j2 T2] (crt t1) (crt t2), TotJ (j1 T1) (pr (j2 T1) (j2 T2)) (Fk (j3 T1) (j3 T2))).
Definition t_const (n : nat) s0 c s : pf := (rl n [s0] Lf Lf, TotJ s0 ('K1 c) s).
Definition t_sucp : pf := (rl 31 [] Lf Lf, TotJ sN m19.sucp sN).
Definition t_rec (n : nat) (fm : Combination -> Combination -> Combination) (tb th : pf) : pf :=
  let Tb := jdg tb in
  (rl n [j1 Tb; j3 Tb; j2 Tb; j2 (jdg th)] (crt tb) (crt th),
   TotJ (Fk (match n with 32 => sN | _ => sB end) (j1 Tb)) (fm (j2 Tb) (j2 (jdg th))) (j3 Tb)).

(** ** Shapes *)
Definition atom (e : Combination) : bool :=
  ceq e 'I || ceq e 'fst || ceq e 'snd || ceq e m19.sucp.
Inductive view := VComp (f g : Combination) | VPr (f g : Combination) | VF3 (X b h : Combination)
  | VK (c : Combination) | VAtom.
Definition viewOf (e : Combination) : view :=
  if atom e then VAtom else
  match e with
  | Fk (Sm (Fk Lf f)) g => VComp f g
  | Fk (Sm (Fk (Sm (Fk (Sm (Fk Lf X)) i)) (Fk Lf b))) (Fk Lf h) => if ceq i 'I then VF3 X b h else VAtom
  | Fk (Sm (Fk (Sm (Fk Lf pp)) f)) g => if ceq pp 'pair then VPr f g else VAtom
  | Fk Lf c => VK c
  | _ => VAtom
  end.

Definition sortOf (t : pf) : Combination := j3 (jdg t).

Fixpoint tinf (k : nat) (s M : Combination) : option pf :=
  match k with 0 => None | S k =>
  if ceq M 'I then Some (t_I s) else
  if ceq M 'fst then match s with Fk s1 s2 => Some (t_fst s1 s2) | _ => None end else
  if ceq M 'snd then match s with Fk s1 s2 => Some (t_snd s1 s2) | _ => None end else
  if ceq M m19.sucp then (if ceq s sN then Some t_sucp else None) else
  match viewOf M with
  | VK c => if ceq c zero then Some (t_const 27 s c sN) else if ceq c tt then Some (t_const 28 s c sB)
            else if ceq c ff then Some (t_const 29 s c sB)
            else if ceq c Lf then Some (t_const 30 s c sU) else None
  | VPr f g => match tinf k s f, tinf k s g with Some t1, Some t2 => Some (t_pr t1 t2) | _, _ => None end
  | VComp f g => match tinf k s g with
                 | Some t2 => match tinf k (sortOf t2) f with Some t1 => Some (t_comp t1 t2) | None => None end
                 | None => None end
  | VF3 X b h =>
      match s with
      | Fk x p =>
          match tinf k p b with
          | Some tb =>
              let s2 := sortOf tb in
              let n := if ceq X RN then 32 else 33 in
              let fm := if ceq X RN then recN else bcase in
              let hs := if ceq X RN then Fk (Fk sN p) s2 else p in
              let xs := if ceq X RN then sN else sB in
              if ceq x xs then
                match tinf k hs h with
                | Some th => if ceq (sortOf th) s2 then Some (t_rec n fm tb th) else None
                | None => None end
              else None
          | None => None end
      | _ => None end
  | VAtom => None
  end end.

(** ** Normalisation *)
Definition ptr (p q : pf) : pf := p_trans p q.
(* pr a b = S2[S2[K pair, a], b] *)
Definition p_prc (pa pb : pf) : pf :=
  let a := lhs pa in let b := lhs pb in
  ptr (p_congSR ('S2['K1 'pair, a]) pb) (p_congSL (rhs pb) (p_congSR ('K1 'pair) pa)).
(* comp (pr f1 f2) g = pr (comp f1 g) (comp f2 g), given tg : TotJ s g _ *)
Definition p_dist s f1 f2 g (tg : pf) : pf :=
  let inner := ptr (p_sdist s ('K1 'pair) f1 g) (p_congSL (comp f1 g) (p_kabs 'pair tg)) in
  ptr (p_sdist s ('S2['K1 'pair, f1]) f2 g) (p_congSL (comp f2 g) inner).
Definition fuelT := 200.

Fixpoint norm (k : nat) (s e : Combination) {struct k} : pf :=
  match k with 0 => p_refl s e | S k =>
  let p1 := match viewOf e with
    | VComp f g =>
        let pg := norm k s g in
        match tinf fuelT s (rhs pg) with
        | Some tg => ptr (p_congSR ('K1 f) pg) (p_pre (norm k (sortOf tg) f) tg)
        | None => p_congSR ('K1 f) pg
        end
    | VPr f g => p_prc (norm k s f) (norm k s g)
    | _ => p_refl s e
    end in
  match redex k s (rhs p1) with
  | Some p2 => ptr p1 (ptr p2 (norm k s (rhs p2)))
  | None => p1
  end end
with redex (k : nat) (s e : Combination) {struct k} : option pf :=
  match k with 0 => None | S k =>
  match tinf fuelT s e with
  | Some t => if ceq (sortOf t) sU && negb (ceq e ('K1 Lf)) then Some (p_unitK t) else redex1 k s e
  | None => redex1 k s e
  end end
with redex1 (k : nat) (s e : Combination) {struct k} : option pf :=
  match k with 0 => None | S k =>
  match viewOf e with
  | VComp f g =>
      if ceq f 'I then Some (p_law1 s g) else
      if ceq g 'I then Some (p_law0 s f) else
      match viewOf f, viewOf g with
      | VComp f1 f2, _ => Some (p_assoc s f1 f2 g)
      | VPr f1 f2, _ => match tinf fuelT s g with Some tg => Some (p_dist s f1 f2 g tg) | None => None end
      | VK c, _ => match tinf fuelT s g with Some tg => Some (p_kabs c tg) | None => None end
      | _, VPr a b =>
          if ceq f 'fst then option_map (p_fstpr a) (tinf fuelT s b) else
          if ceq f 'snd then option_map (p_sndpr b) (tinf fuelT s a) else
          match viewOf f with
          | VF3 X b0 h => recstep k s X b0 h a b
          | _ => None end
      | _, _ => None
      end
  | VPr a b =>
      match viewOf a, viewOf b with
      | VComp fa M, VComp sb M' =>
          if ceq fa 'fst && ceq sb 'snd && ceq M M' then option_map p_etapr (tinf fuelT s M) else None
      | _, _ => None
      end
  | _ => None
  end end
(* comp (X b0 h) (pr a Q), X a recursor, a a constructor form *)
with recstep (k : nat) (s X b0 h a Q : Combination) {struct k} : option pf :=
  match k with 0 => None | S k =>
  let R := 'S2['S2['S2['K1 X, 'I], 'K1 b0], 'K1 h] in
  match tinf fuelT s Q with None => None | Some tQ =>
  let p := sortOf tQ in
  (* unfold at a base constant: e = comp R (pr (K c) Q) ~ comp (comp R (at0 c)) Q ~ comp b' Q *)
  let base (c : Combination) (law : pf) :=
      let m := norm k s (comp (at0 c) Q) in
      if ceq (rhs m) (pr ('K1 c) Q) then
        Some (ptr (p_sym (ptr (p_assoc s R (at0 c) Q) (p_congSR ('K1 R) m))) (p_pre law tQ))
      else None in
  (* unfold at a constructor applied to X0: e = comp R (pr (comp con X0) Q) ~ comp (comp R cm) (pr X0 Q) *)
  let ctor (cm : Combination) (X0 : Combination) (law : pf) :=
      match tinf fuelT s (pr X0 Q) with None => None | Some tXQ =>
      let m := norm k s (comp cm (pr X0 Q)) in
      if ceq (rhs m) (pr (comp m19.sucp X0) Q) then
        Some (ptr (p_sym (ptr (p_assoc s R cm (pr X0 Q)) (p_congSR ('K1 R) m))) (p_pre law tXQ))
      else None end in
  match viewOf a with
  | VK c =>
      if ceq X RN && ceq c zero then base zero (p_recN0 p b0 h) else
      if ceq X BC && ceq c tt then base tt (p_bcT p b0 h) else
      if ceq X BC && ceq c ff then base ff (p_bcF p b0 h) else None
  | VComp con X0 =>
      if ceq X RN && ceq con m19.sucp then ctor stepNm X0 (p_recNS p b0 h) else None
  | _ => None
  end end end.

(** ** Derived builders *)
(* e1 = e2 at s when their normal forms coincide *)
Definition p_eqn k s e1 e2 : pf := ptr (norm k s e1) (p_sym (norm k s e2)).
(* rewrite with L : l = r at s1, under a map M : s -> s1:  nf (l o M) = nf (r o M) at s *)
Definition p_rw k s (L : pf) (M : Combination) : pf :=
  match tinf fuelT s M with
  | Some tM => ptr (p_sym (norm k s (comp (lhs L) M))) (ptr (p_pre L tM) (norm k s (comp (rhs L) M)))
  | None => p_refl s M
  end.
(* from P : Fl = Fr at s', and a map J : s -> s', conclude e1 = e2 at s through the normal forms *)
Definition p_via k s (P : pf) (J e1 e2 : Combination) : pf :=
  match tinf fuelT s J with
  | Some tJ => ptr (norm k s e1) (ptr (p_sym (norm k s (comp (lhs P) J)))
                (ptr (p_pre P tJ) (ptr (norm k s (comp (rhs P) J)) (p_sym (norm k s e2)))))
  | None => p_refl s e1
  end.
(* boolean case, with both cases closed by normal forms *)
Definition by_bcase (k : nat) (p f : Combination) : pf :=
  p_bcase (norm k p (comp f (at0 tt))) (norm k p (comp f (at0 ff))).

(** ** Measures of certificates *)
From Stdlib Require Import NArith.
Fixpoint nsize (c : Combination) : N :=
  match c with Lf => 1 | Sm a => N.succ (nsize a) | Fk a b => N.succ (nsize a + nsize b) end.
(* number of rule and run nodes *)
Fixpoint nrules (c : Combination) : N :=
  match c with
  | Fk (Sm _) (Fk _ (Fk c1 c2)) => N.succ (nrules c1 + nrules c2)
  | Fk Lf (Fk _ _) => 1
  | _ => 0
  end.
