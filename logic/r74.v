(** * r74 (2026-12-04): the search of r60 for the tree logic with booleans (r73).
    As r60, with r73's laws (lawLB), sorts (soB), signatures (sigTupB, a fork
    tagging a boolean) and checker (chkB).  New: on an argument of sort
    boolean, "induction" is the boolean case (rule 11): both sides are
    evaluated at true and at false.  Output is checked by chkB. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree.
From Reflect Require Import r28 r42 r45 r48 r51 r53 r57 r59 r60 r73.

Definition cBcase (Cb Cs f G H ps : Combination) := Fk (tg 11) (Fk (Fk Cb Cs) (Fk f (Fk G (Fk H ps)))).

Fixpoint nrmB (k : nat) (A : Combination) : Combination * Combination :=
  match k with
  | 0 => (A, cRefl A NA)
  | S k =>
    match A with
    | Fk (Fk H T) Lf =>
      let fix nrms (T : Combination) : Combination * Combination :=
        match T with
        | Fk t T2 => let (t', c) := nrmB k t in let (T', cs) := nrms T2 in (Fk t' T', Fk c cs)
        | _ => (T, Lf)
        end in
      let (H', cH) := nrmB k H in
      let (T', cTs) := nrms T in
      let A1 := cpT H' T' in
      let c1 := cTrans (cCongH cH T) (cCongT H' cTs NA) in
      match lawLB A1 with
      | Some B => let (B', cB) := nrmB k B in (B', cTrans c1 (cTrans (cLaw A1 NA) cB))
      | None => (A1, c1)
      end
    | _ => (A, cRefl A NA)
    end
  end.
Definition fuelB := 60.
Definition nfB (A : Combination) : Combination := fst (nrmB fuelB A).
Definition joinCB (A B N : Combination) : Combination :=
  let (A', cA) := nrmB fuelB A in let (B', cB) := nrmB fuelB B in cTrans (cWeak cA N) (cSym (cWeak cB N)).

(** signatures as trees: Lf number, Sm Lf list, Fk Lf Lf boolean *)
Definition tagTB (s : sort3) : Combination := match s with SN => Lf | SL => Sm Lf | SB => Fk Lf Lf end.
Definition sigTupB (sig : list sort3) : Combination := Sm (tupT (map tagTB sig)).
Definition dfltB (s : sort3) : Combination := match s with SN => Lf | SL => nilT | SB => ffT end.

Definition mkLibB (cs : list Combination) : list entry :=
  flat_map (fun c => match chkB c with Some (Fk (Fk L R) N) => [(c, L, R, N)] | _ => [] end) cs.

Definition topB (lib : list entry) (N t : Combination) : option (Combination * Combination) :=
  (fix go (l : list entry) : option (Combination * Combination) :=
     match l with
     | [] => None
     | (C, L, R, NL) :: l =>
       match NL with
       | Fk _ _ => go l
       | _ =>
         match mtch L t [] with
         | Some s =>
           let sg := sigOfB NL in
           let Ts := tupT (map (fun i => match lookupS i s with Some u => u | None => dfltB (nth i sg SN) end) (seq 0 (length sg))) in
           if instOKB Ts NL N && ceqT (nfB (cpT L Ts)) t then
             let R' := nfB (cpT R Ts) in
             Some (R', cTrans (joinCB t (cpT L Ts) N) (cTrans (cInst C Ts N) (joinCB (cpT R Ts) R' N)))
           else go l
         | None => go l
         end
       end
     end) lib.

Fixpoint rwB (lib : list entry) (N t : Combination) {struct t} : option (Combination * Combination) :=
  match topB lib N t with
  | Some r => Some r
  | None =>
    match t with
    | Fk (Fk H T) Lf =>
      let fix rws (T : Combination) : option (Combination * Combination) :=
        match T with
        | Fk a T2 =>
          match rwB lib N a with
          | Some (a', ca) => Some (Fk a' T2, Fk ca (reflsT T2 N))
          | None => match rws T2 with Some (T2', cs) => Some (Fk a T2', Fk (cRefl a N) cs) | None => None end
          end
        | _ => None
        end in
      match rws T with Some (T', Cs) => Some (cpT H T', cCongT H Cs N) | None => None end
    | _ => None
    end
  end.

Fixpoint nfLB (k : nat) (lib : list entry) (N A : Combination) : Combination * Combination :=
  let (A1, c1) := nrmB fuelB A in
  let c1' := cWeak c1 N in
  match k with
  | 0 => (A1, c1')
  | S k =>
    match rwB lib N A1 with
    | None => (A1, c1')
    | Some (A2, c2) => let (A3, c3) := nfLB k lib N A2 in (A3, cTrans c1' (cTrans c2 c3))
    end
  end.
Definition nflB lib N A := nfLB 30 lib N A.
Definition joinLB (lib : list entry) (A B N : Combination) : option Combination :=
  let (A', cA) := nflB lib N A in let (B', cB) := nflB lib N B in
  if ceqT A' B' then Some (cTrans cA (cSym cB)) else None.

Definition swapSigB (i : nat) (sig : list sort3) : list sort3 :=
  map (fun j => nth (if j =? 0 then i else if j =? i then 0 else j) sig SN) (seq 0 (length sig)).

Fixpoint prvB (d : nat) (lib : list entry) (A B N : Combination) {struct d} : option Combination :=
  match joinLB lib A B N with
  | Some c => Some c
  | None =>
  match d with
  | 0 => None
  | S d =>
    let sig := sigOfB N in
    let (A', cA) := nflB lib N A in
    let (B', cB) := nflB lib N B in
    let wrap (c : Combination) : Combination := cTrans cA (cTrans c (cSym cB)) in
    let gen : option Combination :=
      match commonS A' B' with
      | [] => None
      | s :: _ =>
        match soB sig s with
        | None => None
        | Some so =>
          let n := length sig in let v := proj n in
          let N2 := sigTupB (sig ++ [so]) in
          let A2 := rep s v A' in let B2 := rep s v B' in
          obind (prvB d lib A2 B2 N2) (fun c =>
          obind (joinLB lib A' (cpT A2 (extT n s)) N) (fun j1 =>
          obind (joinLB lib (cpT B2 (extT n s)) B' N) (fun j2 =>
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
          if numcB c N then
          obind (prvB d lib (cpT G (replTs c ps)) (replT c B') N) (fun c0 =>
          obind (prvB d lib (cpT H (Fk (pcT c) (Fk (cpT Hd (Fk (pcT c) ps)) ps))) B' N) (fun c1 =>
          Some (wrap (cCases c0 c1 A' B'))))
          else None
        end
      | _ => None
      end in
    (** induction (or, on a boolean, the case) on argument 0, at the signature Ns *)
    let ind0 (A0 B0 Ns : Combination) : option Combination :=
      match Ns with
      | Sm (Fk Lf L) =>
        let ps := prsLt (tg 1) L in
        firstSome (fun tmpl : bool =>
          let T := if tmpl then A0 else B0 in
          let O := if tmpl then B0 else A0 in
          let G := cpT T (Fk Lf (prsLt (tg 0) L)) in
          let H := abs (fst (nflB lib Ns T)) (fst (nflB lib Ns (cpT T (Fk SP0 ps)))) in
          obind (joinLB lib (cpT T (Fk Lf ps)) (cpT G ps) Ns) (fun tb =>
          obind (joinLB lib (cpT T (Fk SP0 ps)) (cpT H (Fk P0 (Fk T ps))) Ns) (fun ts =>
          obind (prvB d lib (cpT O (Fk Lf ps)) (cpT G ps) Ns) (fun ob =>
          obind (prvB d lib (cpT O (Fk SP0 ps)) (cpT H (Fk P0 (Fk O ps))) Ns) (fun os =>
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
          let H := absL (fst (nflB lib Nst (cpT T (Fk Pr1 p2)))) (fst (nflB lib Nst (cpT T (Fk cons01 p2)))) in
          let rhs (F : Combination) := cpT H (Fk P0 (Fk Pr1 (Fk (cpT F (Fk Pr1 p2)) (mapcpT ps (Fk Pr1 p2))))) in
          obind (joinLB lib (cpT T (Fk nilT ps)) (cpT G ps) Ns) (fun tb =>
          obind (joinLB lib (cpT T (Fk cons01 p2)) (rhs T) Nst) (fun ts =>
          obind (prvB d lib (cpT O (Fk nilT ps)) (cpT G ps) Ns) (fun ob =>
          obind (prvB d lib (cpT O (Fk cons01 p2)) (rhs O) Nst) (fun os =>
          let cT := cIndL tb ts T G H ps in
          let cO := cIndL ob os O G H ps in
          Some (if tmpl then cTrans cT (cSym cO) else cTrans cO (cSym cT))))))) [true; false]
      | Sm (Fk (Fk _ _) L) =>
        (** the boolean case: G and H are the template at true and at false *)
        let ps := prsLt (tg 1) L in
        firstSome (fun tmpl : bool =>
          let T := if tmpl then A0 else B0 in
          let O := if tmpl then B0 else A0 in
          let G := fst (nflB lib (sigTupB (tagsOfB L)) (cpT T (Fk ttT (prsLt (tg 0) L)))) in
          let H := fst (nflB lib (sigTupB (tagsOfB L)) (cpT T (Fk ffT (prsLt (tg 0) L)))) in
          obind (joinLB lib (cpT T (Fk ttT ps)) (cpT G ps) Ns) (fun tb =>
          obind (joinLB lib (cpT T (Fk ffT ps)) (cpT H ps) Ns) (fun ts =>
          obind (prvB d lib (cpT O (Fk ttT ps)) (cpT G ps) Ns) (fun ob =>
          obind (prvB d lib (cpT O (Fk ffT ps)) (cpT H ps) Ns) (fun os =>
          let cT := cBcase tb ts T G H ps in
          let cO := cBcase ob os O G H ps in
          Some (if tmpl then cTrans cT (cSym cO) else cTrans cO (cSym cT))))))) [true; false]
      | _ => None
      end in
    let ind : option Combination :=
      firstSome (fun i =>
        if i =? 0 then obind (ind0 A' B' N) (fun c => Some (wrap c)) else
        let sg := swT i (length sig) in
        let Ns := sigTupB (swapSigB i sig) in
        let As := fst (nflB lib Ns (cpT A' sg)) in
        let Bs := fst (nflB lib Ns (cpT B' sg)) in
        obind (ind0 As Bs Ns) (fun c =>
        obind (joinLB lib A' (cpT As sg) N) (fun j1 =>
        obind (joinLB lib (cpT Bs sg) B' N) (fun j2 =>
        Some (wrap (cTrans j1 (cTrans (cInst c sg N) j2))))))) (seq 0 (length sig)) in
    match gen with Some c => Some c | None =>
    match cases with Some c => Some c | None => ind end end
  end
  end.

Definition searchB (d : nat) (lib : list entry) (A B N : Combination) : Combination :=
  match prvB d lib A B N with Some c => c | None => Lf end.

(** ** Booleans, found by the search with an empty library, checked by chkB *)
Definition sB : Combination := sigTupB [SB].
Definition sBB : Combination := sigTupB [SB; SB].
Definition sBL : Combination := sigTupB [SB; SL].

Definition s_andtt := searchB 2 [] (and2 P0 ttT) P0 sB.                     (** b && tt = b *)
Lemma s_andtt_ok : chkB s_andtt = Some (Fk (Fk (and2 P0 ttT) P0) sB). Proof. vm_compute. reflexivity. Qed.

Definition s_notnot := searchB 2 [] (not1 (not1 P0)) P0 sB.                 (** not (not b) = b *)
Lemma s_notnot_ok : chkB s_notnot = Some (Fk (Fk (not1 (not1 P0)) P0) sB). Proof. vm_compute. reflexivity. Qed.

Definition s_itexx := searchB 2 [] (ite3 P0 Pr1 Pr1) Pr1 sBL.              (** if b then xs else xs = xs *)
Lemma s_itexx_ok : chkB s_itexx = Some (Fk (Fk (ite3 P0 Pr1 Pr1) Pr1) sBL). Proof. vm_compute. reflexivity. Qed.

Definition s_andcomm := searchB 3 [] (and2 P0 Pr1) (and2 Pr1 P0) sBB.       (** b && c = c && b *)
Lemma s_andcomm_ok : chkB s_andcomm = Some (Fk (Fk (and2 P0 Pr1) (and2 Pr1 P0)) sBB). Proof. vm_compute. reflexivity. Qed.

Definition s_demorgan := searchB 3 [] (not1 (and2 P0 Pr1)) (or2 (not1 P0) (not1 Pr1)) sBB.   (** not (b && c) = not b || not c *)
Lemma s_demorgan_ok : chkB s_demorgan = Some (Fk (Fk (not1 (and2 P0 Pr1)) (or2 (not1 P0) (not1 Pr1))) sBB).
Proof. vm_compute. reflexivity. Qed.

(** Read on values: the statements hold at every boolean (and list). *)
Theorem and_tt_by_search : forall b, isbool b = true -> evB (and2 P0 ttT) [b] = b.
Proof.
  intros b H. pose proof (chkB_sound _ _ _ _ s_andtt_ok) as U. cbn [holdsB sB sigTupB sigOfB tagsOfB tagTB map tupT] in U.
  apply (U [b]). constructor; [exact H|constructor].
Qed.
Theorem not_not_by_search : forall b, isbool b = true -> evB (not1 (not1 P0)) [b] = b.
Proof.
  intros b H. pose proof (chkB_sound _ _ _ _ s_notnot_ok) as U. cbn [holdsB sB sigTupB sigOfB tagsOfB tagTB map tupT] in U.
  apply (U [b]). constructor; [exact H|constructor].
Qed.
Theorem ite_same_by_search : forall b xs, isbool b = true -> islst xs = true -> evB (ite3 P0 Pr1 Pr1) [b; xs] = xs.
Proof.
  intros b xs H1 H2. pose proof (chkB_sound _ _ _ _ s_itexx_ok) as U. cbn [holdsB sBL sigTupB sigOfB tagsOfB tagTB map tupT] in U.
  apply (U [b; xs]). constructor; [exact H1|constructor; [exact H2|constructor]].
Qed.
Theorem demorgan_by_search : forall b c, isbool b = true -> isbool c = true ->
  evB (not1 (and2 P0 Pr1)) [b; c] = evB (or2 (not1 P0) (not1 Pr1)) [b; c].
Proof.
  intros b c H1 H2. pose proof (chkB_sound _ _ _ _ s_demorgan_ok) as U. cbn [holdsB sBB sigTupB sigOfB tagsOfB tagTB map tupT] in U.
  apply (U [b; c]). constructor; [exact H1|constructor; [exact H2|constructor]].
Qed.

(** The list examples of r60 are still found and checked under the new logic. *)
Definition sLB : Combination := sigTupB [SL].
Definition s_revrevB := searchB 4 [] (rev1 (rev1 P0)) P0 sLB.
Lemma s_revrevB_ok : chkB s_revrevB = Some (Fk (Fk (rev1 (rev1 P0)) P0) sLB). Proof. vm_compute. reflexivity. Qed.

Eval vm_compute in (csz s_andtt, csz s_notnot, csz s_itexx, csz s_andcomm, csz s_demorgan, csz s_revrevB).
Definition r74_results := (chkB_sound, and_tt_by_search, not_not_by_search, ite_same_by_search, demorgan_by_search, s_revrevB_ok).
Print Assumptions r74_results.
