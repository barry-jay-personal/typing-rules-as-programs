(** * r60 (2026-12-03): the search of r57 for the tree logic with lists (r59).
    Goals carry a signature of sorts.  Induction on an argument of sort
    number uses rule 6, on a list rule 10; a swap moves the argument to
    the front, permuting the signature; a generalised subterm becomes a new
    argument of its own sort; the case split needs a number.  Output is
    checked by chkL. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree.
From Reflect Require Import r28 r42 r45 r48 r51 r53 r57 r59.

Definition cIndL (Cb Cs f G H ps : Combination) := Fk (tg 10) (Fk (Fk Cb Cs) (Fk f (Fk G (Fk H ps)))).

Fixpoint nrmS (k : nat) (A : Combination) : Combination * Combination :=
  match k with
  | 0 => (A, cRefl A NA)
  | S k =>
    match A with
    | Fk (Fk H T) Lf =>
      let fix nrms (T : Combination) : Combination * Combination :=
        match T with
        | Fk t T2 => let (t', c) := nrmS k t in let (T', cs) := nrms T2 in (Fk t' T', Fk c cs)
        | _ => (T, Lf)
        end in
      let (H', cH) := nrmS k H in
      let (T', cTs) := nrms T in
      let A1 := cpT H' T' in
      let c1 := cTrans (cCongH cH T) (cCongT H' cTs NA) in
      match lawL A1 with
      | Some B => let (B', cB) := nrmS k B in (B', cTrans c1 (cTrans (cLaw A1 NA) cB))
      | None => (A1, c1)
      end
    | _ => (A, cRefl A NA)
    end
  end.
Definition fuelS := 60.
Definition nfS (A : Combination) : Combination := fst (nrmS fuelS A).
Definition joinCS (A B N : Combination) : Combination :=
  let (A', cA) := nrmS fuelS A in let (B', cB) := nrmS fuelS B in cTrans (cWeak cA N) (cSym (cWeak cB N)).

(** signatures as trees *)
Definition tagT (s : sort) : Combination := match s with SN => Lf | SL => Sm Lf end.
Definition sigTup (sig : list sort) : Combination := Sm (tupT (map tagT sig)).
Definition dflt (s : sort) : Combination := match s with SN => Lf | SL => nilT end.

(** ** The library, as in r57, checked by chkL. *)
Definition mkLibS (cs : list Combination) : list entry :=
  flat_map (fun c => match chkL c with Some (Fk (Fk L R) N) => [(c, L, R, N)] | _ => [] end) cs.

Definition topS (lib : list entry) (N t : Combination) : option (Combination * Combination) :=
  (fix go (l : list entry) : option (Combination * Combination) :=
     match l with
     | [] => None
     | (C, L, R, NL) :: l =>
       match NL with
       | Fk _ _ => go l
       | _ =>
         match mtch L t [] with
         | Some s =>
           let sg := sigOf NL in
           let Ts := tupT (map (fun i => match lookupS i s with Some u => u | None => dflt (nth i sg SN) end) (seq 0 (length sg))) in
           if instOK Ts NL N && ceqT (nfS (cpT L Ts)) t then
             let R' := nfS (cpT R Ts) in
             Some (R', cTrans (joinCS t (cpT L Ts) N) (cTrans (cInst C Ts N) (joinCS (cpT R Ts) R' N)))
           else go l
         | None => go l
         end
       end
     end) lib.

Fixpoint rwS (lib : list entry) (N t : Combination) {struct t} : option (Combination * Combination) :=
  match topS lib N t with
  | Some r => Some r
  | None =>
    match t with
    | Fk (Fk H T) Lf =>
      let fix rws (T : Combination) : option (Combination * Combination) :=
        match T with
        | Fk a T2 =>
          match rwS lib N a with
          | Some (a', ca) => Some (Fk a' T2, Fk ca (reflsT T2 N))
          | None => match rws T2 with Some (T2', cs) => Some (Fk a T2', Fk (cRefl a N) cs) | None => None end
          end
        | _ => None
        end in
      match rws T with Some (T', Cs) => Some (cpT H T', cCongT H Cs N) | None => None end
    | _ => None
    end
  end.

Fixpoint nfLS (k : nat) (lib : list entry) (N A : Combination) : Combination * Combination :=
  let (A1, c1) := nrmS fuelS A in
  let c1' := cWeak c1 N in
  match k with
  | 0 => (A1, c1')
  | S k =>
    match rwS lib N A1 with
    | None => (A1, c1')
    | Some (A2, c2) => let (A3, c3) := nfLS k lib N A2 in (A3, cTrans c1' (cTrans c2 c3))
    end
  end.
Definition nflS lib N A := nfLS 30 lib N A.
Definition joinLS (lib : list entry) (A B N : Combination) : option Combination :=
  let (A', cA) := nflS lib N A in let (B', cB) := nflS lib N B in
  if ceqT A' B' then Some (cTrans cA (cSym cB)) else None.

(** Stuck recursions of either kind, for generalisation. *)
Definition isRecAppS (t : Combination) : bool :=
  match t with Fk (Fk (Fk (Fk _ _) (Sm _)) _) Lf | Fk (Fk (Fk (Fk _ _) (Fk _ _)) _) Lf => true | _ => false end.
Fixpoint subsS (t : Combination) : list Combination :=
  (if isRecAppS t then [t] else []) ++
  match t with
  | Fk (Fk H T) Lf =>
      let fix subss (T : Combination) : list Combination :=
        match T with Fk a T2 => subsS a ++ subss T2 | _ => [] end in
      subss T
  | _ => []
  end.
Definition commonS (A B : Combination) : list Combination :=
  filter (fun s => existsb (ceqT s) (subsS B)) (subsS A).

(** Read a term at (a, l, ys) as a term at (a, l, r, ys), the target becoming r. *)
Fixpoint absL (tgt t : Combination) : Combination :=
  if ceqT t tgt then Pr2 else
  match t with
  | Sm (Sm n) => if natOf n <? 2 then t else Sm (Sm (Sm n))
  | Fk (Fk H T) Lf =>
      let fix abss (T : Combination) : Combination :=
        match T with Fk a T2 => Fk (absL tgt a) (abss T2) | _ => T end in
      cpT H (abss T)
  | _ => t
  end.

Definition swapSig (i : nat) (sig : list sort) : list sort :=
  map (fun j => nth (if j =? 0 then i else if j =? i then 0 else j) sig SN) (seq 0 (length sig)).

Fixpoint prvS (d : nat) (lib : list entry) (A B N : Combination) {struct d} : option Combination :=
  match joinLS lib A B N with
  | Some c => Some c
  | None =>
  match d with
  | 0 => None
  | S d =>
    let sig := sigOf N in
    let (A', cA) := nflS lib N A in
    let (B', cB) := nflS lib N B in
    let wrap (c : Combination) : Combination := cTrans cA (cTrans c (cSym cB)) in
    let gen : option Combination :=
      match commonS A' B' with
      | [] => None
      | s :: _ =>
        match soT sig s with
        | None => None
        | Some so =>
          let n := length sig in let v := proj n in
          let N2 := sigTup (sig ++ [so]) in
          let A2 := rep s v A' in let B2 := rep s v B' in
          obind (prvS d lib A2 B2 N2) (fun c =>
          obind (joinLS lib A' (cpT A2 (extT n s)) N) (fun j1 =>
          obind (joinLS lib (cpT B2 (extT n s)) B' N) (fun j2 =>
          Some (wrap (cTrans j1 (cTrans (cInst c (extT n s) N) j2))))))
        end
      end in
    let cases : option Combination :=
      match A' with
      | Fk (Fk (Fk (Fk G H) (Sm w)) (Fk c ps)) Lf =>
        let Hd := Fk (Fk G H) (Sm w) in
        match N with
        | Fk _ _ => None
        | _ =>
          if numc c N then
          obind (prvS d lib (cpT G (replTs c ps)) (replT c B') N) (fun c0 =>
          obind (prvS d lib (cpT H (Fk (pcT c) (Fk (cpT Hd (Fk (pcT c) ps)) ps))) B' N) (fun c1 =>
          Some (wrap (cCases c0 c1 A' B'))))
          else None
        end
      | _ => None
      end in
    (** induction on argument 0, at the signature Ns *)
    let ind0 (A0 B0 Ns : Combination) : option Combination :=
      match Ns with
      | Sm (Fk Lf L) =>
        let ps := prsLt (tg 1) L in
        firstSome (fun tmpl : bool =>
          let T := if tmpl then A0 else B0 in
          let O := if tmpl then B0 else A0 in
          let G := cpT T (Fk Lf (prsLt (tg 0) L)) in
          let H := abs (fst (nflS lib Ns T)) (fst (nflS lib Ns (cpT T (Fk SP0 ps)))) in
          obind (joinLS lib (cpT T (Fk Lf ps)) (cpT G ps) Ns) (fun tb =>
          obind (joinLS lib (cpT T (Fk SP0 ps)) (cpT H (Fk P0 (Fk T ps))) Ns) (fun ts =>
          obind (prvS d lib (cpT O (Fk Lf ps)) (cpT G ps) Ns) (fun ob =>
          obind (prvS d lib (cpT O (Fk SP0 ps)) (cpT H (Fk P0 (Fk O ps))) Ns) (fun os =>
          let cT := cInd tb ts T G H ps in
          let cO := cInd ob os O G H ps in
          Some (if tmpl then cTrans cT (cSym cO) else cTrans cO (cSym cT))))))) [true; false]
      | Sm (Fk (Sm _) L) =>
        let ps := prsLt (tg 1) L in
        let p2 := prsLt (tg 2) L in
        let Nst := Sm (Fk Lf (Fk (Sm Lf) L)) in
        let cons01 := cpT consT (Fk P0 (Fk Pr1 Lf)) in
        firstSome (fun tmpl : bool =>
          let T := if tmpl then A0 else B0 in
          let O := if tmpl then B0 else A0 in
          let G := cpT T (Fk nilT (prsLt (tg 0) L)) in
          let H := absL (fst (nflS lib Nst (cpT T (Fk Pr1 p2)))) (fst (nflS lib Nst (cpT T (Fk cons01 p2)))) in
          let rhs (F : Combination) := cpT H (Fk P0 (Fk Pr1 (Fk (cpT F (Fk Pr1 p2)) (mapcpT ps (Fk Pr1 p2))))) in
          obind (joinLS lib (cpT T (Fk nilT ps)) (cpT G ps) Ns) (fun tb =>
          obind (joinLS lib (cpT T (Fk cons01 p2)) (rhs T) Nst) (fun ts =>
          obind (prvS d lib (cpT O (Fk nilT ps)) (cpT G ps) Ns) (fun ob =>
          obind (prvS d lib (cpT O (Fk cons01 p2)) (rhs O) Nst) (fun os =>
          let cT := cIndL tb ts T G H ps in
          let cO := cIndL ob os O G H ps in
          Some (if tmpl then cTrans cT (cSym cO) else cTrans cO (cSym cT))))))) [true; false]
      | _ => None
      end in
    let ind : option Combination :=
      firstSome (fun i =>
        if i =? 0 then obind (ind0 A' B' N) (fun c => Some (wrap c)) else
        let sg := swT i (length sig) in
        let Ns := sigTup (swapSig i sig) in
        let As := fst (nflS lib Ns (cpT A' sg)) in
        let Bs := fst (nflS lib Ns (cpT B' sg)) in
        obind (ind0 As Bs Ns) (fun c =>
        obind (joinLS lib A' (cpT As sg) N) (fun j1 =>
        obind (joinLS lib (cpT Bs sg) B' N) (fun j2 =>
        Some (wrap (cTrans j1 (cTrans (cInst c sg N) j2))))))) (seq 0 (length sig)) in
    match gen with Some c => Some c | None =>
    match cases with Some c => Some c | None => ind end end
  end
  end.

Definition searchS (d : nat) (lib : list entry) (A B N : Combination) : Combination :=
  match prvS d lib A B N with Some c => c | None => Lf end.
Definition okL (c : Combination) : bool := match chkL c with Some _ => true | None => false end.

(** ** Lists *)
Definition cons2 (a b : Combination) : Combination := cpT consT (Fk a (Fk b Lf)).
Definition appR : Combination := lrecT P0 (cons2 P0 Pr2).                     (** app xs ys *)
Definition app2 (a b : Combination) : Combination := cpT appR (Fk a (Fk b Lf)).
Definition revR : Combination := lrecT nilT (app2 Pr2 (cons2 P0 nilT)).       (** rev xs *)
Definition rev1 (a : Combination) : Combination := cpT revR (Fk a Lf).
Definition sL : Combination := sigTup [SL].
Definition sLL : Combination := sigTup [SL; SL].
Definition sLLL : Combination := sigTup [SL; SL; SL].


(** ** Found by the search with an empty library, checked by chkL *)
Definition s_appnil := searchS 3 [] (app2 P0 nilT) P0 sL.                                 (** xs ++ [] = xs *)
Lemma s_appnil_ok : chkL s_appnil = Some (Fk (Fk (app2 P0 nilT) P0) sL). Proof. vm_compute. reflexivity. Qed.

Definition s_appassoc := searchS 3 [] (app2 (app2 P0 Pr1) Pr2) (app2 P0 (app2 Pr1 Pr2)) sLLL.
Lemma s_appassoc_ok : chkL s_appassoc = Some (Fk (Fk (app2 (app2 P0 Pr1) Pr2) (app2 P0 (app2 Pr1 Pr2))) sLLL).
Proof. vm_compute. reflexivity. Qed.

Definition s_revapp := searchS 5 [] (rev1 (app2 P0 Pr1)) (app2 (rev1 Pr1) (rev1 P0)) sLL.
Lemma s_revapp_ok : chkL s_revapp = Some (Fk (Fk (rev1 (app2 P0 Pr1)) (app2 (rev1 Pr1) (rev1 P0))) sLL).
Proof. vm_compute. reflexivity. Qed.

Definition s_revrev := searchS 4 [] (rev1 (rev1 P0)) P0 sL.                               (** rev (rev xs) = xs *)
Lemma s_revrev_ok : chkL s_revrev = Some (Fk (Fk (rev1 (rev1 P0)) P0) sL). Proof. vm_compute. reflexivity. Qed.

(** Length, mixing the sorts: length (xs ++ ys) = length xs + length ys. *)
Definition lenR : Combination := lrecT Lf (cpT (Sm Lf) (Fk Pr2 Lf)).
Definition len1 (a : Combination) : Combination := cpT lenR (Fk a Lf).
Definition s_lenapp := searchS 4 [] (len1 (app2 P0 Pr1)) (add (len1 P0) (len1 Pr1)) sLL.
Lemma s_lenapp_ok : chkL s_lenapp = Some (Fk (Fk (len1 (app2 P0 Pr1)) (add (len1 P0) (len1 Pr1))) sLL).
Proof. vm_compute. reflexivity. Qed.

(** Read on lists: rev (rev xs) = xs. *)
Theorem rev_rev_by_search : forall xs, islst xs = true ->
  evL (rev1 (rev1 P0)) [xs] = xs.
Proof.
  intros xs H. pose proof (chkL_sound _ _ _ _ s_revrev_ok) as U. cbn [holdsS sL sigTup sigOf] in U.
  apply (U [xs]). constructor; [exact H|constructor].
Qed.
Print Assumptions rev_rev_by_search.
Eval vm_compute in (csz s_appnil, csz s_appassoc, csz s_revapp, csz s_revrev, csz s_lenapp).
