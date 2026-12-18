From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskSemantics DecoderMaskDisjoint.
Module CSRPortPriority.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Module L := LoFirrtl.
Record row := Row {
 masked:VarOrder.T; test:VarOrder.T; mask:bits; tag:bits; dest:VarOrder.T; payload:bits
}.
Record footer := Footer { final:VarOrder.T; condition:VarOrder.T; left:bits; right:bits }.
Definition lit x := @Econst VarOrder.T (Fuint (size x)) x.
Definition ref i := @Eref VarOrder.T i.
Definition root last (xs:seq row) := if xs is r::_ then dest r else final last.
Fixpoint width last (xs:seq row) := if xs is r::tail then maxn (size (payload r)) (width last tail)
 else maxn (size (left last)) (size (right last)).
Fixpoint circuit src last (xs:seq row) : seq C.stmt :=
 if xs is r::tail then
 @Snode VarOrder.T (masked r) (@Eprim_binop VarOrder.T Band (ref src) (lit (mask r))) ::
 @Snode VarOrder.T (test r) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (tag r)) (ref (masked r))) ::
 @Snode VarOrder.T (dest r) (@Emux VarOrder.T (ref (test r)) (lit (payload r)) (ref (root last tail))) ::
 circuit src last tail
 else [::@Snode VarOrder.T (final last) (@Emux VarOrder.T (ref (condition last)) (lit (left last)) (lit (right last)))].
Definition padded n x := zext (n - size x) x.
Definition mask64 := from_nat 64 28799.
Definition exact_match target r := (mask64 == padded 64 (mask r)) && (target == padded 64 (tag r)).
Definition conflict target r := andB target (padded 64 (mask r)) != andB (padded 64 (tag r)) mask64.
Definition bounded r := (size (mask r) <= 64) && (size (tag r) <= 64).
Fixpoint evaluate target last (xs:seq row) : option bits :=
 if xs is r::tail then
 if bounded r then
 if exact_match target r then Some (low (width last xs) (padded (width last xs) (payload r)))
 else if conflict target r then
    if evaluate target last tail is Some t then Some (low (width last xs) (zext (width last xs - width last tail) t)) else None
 else None else None else None.
Section Proofs.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (phase:LoFormalExpr.LoFormalExpr.formal_phase)
 (s:Store.t) (te:TE.env) (src:VarOrder.T) (last:footer).
Hypothesis Word : TE.vtyp src te = Fuint 64.
Definition equations xs := forall d e, List.In (@Snode VarOrder.T d e) (circuit src last xs) ->
 N.final_node_equation choices phase [::] te s d e.
Lemma rest r tail : equations (r::tail) -> equations tail.
Proof. move=> H d e M. apply H. do 3 right. exact M. Qed.
Lemma typed xs : equations xs -> TE.vtyp (root last xs) te = Fuint (width last xs).
Proof.
 elim: xs => [|r tail IH] H.
 - have T:=proj1 (H (final last) (@Emux VarOrder.T (ref (condition last)) (lit (left last)) (lit (right last))) ltac:(by left)).
   exact T.
 - have T:=proj1 (H (dest r) (@Emux VarOrder.T (ref (test r)) (lit (payload r)) (ref (root last tail))) ltac:(do 2 right;by left)).
   cbn [L.type_of_fexpr ref lit] in T. rewrite (IH (rest _ _ H)) in T. exact T.
Qed.
Lemma maximum a b : Nat.max a b = maxn a b.
Proof. case: (leqP a b) => H.
 - apply Nat.max_r. exact (elimT ssrnat.leP H).
 - apply Nat.max_l. exact (elimT ssrnat.leP (ltnW H)).
Qed.
Lemma select r tail : equations (r::tail) ->
 Store.acc (dest r) s = low (width last (r::tail))
 (if ~~ is_zero (Store.acc (test r) s) then padded (width last (r::tail)) (payload r)
  else zext (width last (r::tail) - width last tail) (Store.acc (root last tail) s)).
Proof.
 move=> H.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (H (dest r)
 (@Emux VarOrder.T (ref (test r)) (lit (payload r)) (ref (root last tail))) ltac:(do 2 right;by left)) Logic.eq_refl.
 unfold ref,lit in E. rewrite value_mux !value_ref value_literal in E.
 cbn [L.type_of_fexpr] in E. rewrite (typed _ (rest _ _ H)) fit_uint_low in E.
 rewrite E. unfold padded. cbn [width]. rewrite !maximum ?subnn ?zext0. reflexivity.
Qed.
Lemma tested r tail : equations (r::tail) -> bounded r ->
 ~~ is_zero (Store.acc (test r) s) = (padded 64 (tag r) == low 64 (andB (Store.acc src s) (padded 64 (mask r)))).
Proof.
 move=> H /andP[M T].
 have [Ty Eq]:=band_literal_node _ _ _ _ _ _ _ _ _ _ M Logic.eq_refl Word
 (H (masked r) (@Eprim_binop VarOrder.T Band (ref src) (lit (mask r))) ltac:(by left)).
 rewrite fit_uint_low in Eq. have Len:size (Store.acc (masked r) s)=64 by rewrite Eq size_low.
 have E:=equal_literal_node _ _ _ _ _ _ _ _ _ _ T Logic.eq_refl Len Ty
 (H (test r) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (tag r)) (ref (masked r))) ltac:(right;by left)).
 rewrite E Eq /padded. by case:(_ == _).
Qed.
Theorem priority xs target word :
 equations xs -> target = low 64 (andB (Store.acc src s) mask64) ->
 evaluate target last xs = Some word -> Store.acc (root last xs) s = word.
Proof.
 move=> H Pattern. elim: xs H word => [|r tail IH] H word //.
 cbn [evaluate]. case Bound:(bounded r); last discriminate.
 have T:=tested _ _ H Bound. have V:=select _ _ H. rewrite T in V.
 case Hit:(exact_match target r).
 - move/andP:Hit=>[/eqP Mask /eqP Tag]. unfold padded in Mask,Tag,V. rewrite -Tag -Mask -Pattern eqxx in V.
   move=> Eq. exact (Logic.eq_trans V (congr1 (fun t => odflt word t) Eq)).
 case Bad:(conflict target r); last discriminate.
 have /andP[M _]:=Bound. have Size:size (padded 64 (mask r)) = 64 by rewrite /padded size_zext addnC subnK.
 have Miss:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 64 (Store.acc src s)
   mask64 (padded 64 (mask r)) target (padded 64 (tag r)) (size_from_nat _ _) Size Bad (introT eqP Pattern).
 rewrite (negbTE Miss) in V.
 case Eval:(evaluate target last tail)=>[v|]; last discriminate.
 rewrite (IH (rest _ _ H) v Eval) in V.
 move=> Eq. exact (Logic.eq_trans V (congr1 (fun t => odflt word t) Eq)).
Qed.
End Proofs.
Print Assumptions priority.
End CSRPortPriority.
