From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskSemantics DecoderMaskDisjoint.
From NutFixed Require Import CSRPortPriority RFPortJointField.
Module RFJointWBPriority.
Import CSRPortPriority.CSRPortPriority.
Section Decode.
Variables (query:bits) (hi lo:nat) (bad:bits).
Definition skip r := (extract hi lo (padded 64 (mask r))==ones (hi-lo+1)) &&
                      (extract hi lo (padded 64 (tag r))==bad).
Hypothesis Valid:size query=64.
Definition same target r := (query == padded 64 (mask r)) && (target == padded 64 (tag r)).
Definition apart target r := andB target (padded 64 (mask r)) != andB (padded 64 (tag r)) query.
Fixpoint evaluate target last (xs:seq row) : option bits :=
 if xs is r::tail then
 if bounded r then
 if same target r then Some (low (width last xs) (padded (width last xs) (payload r)))
 else if apart target r || skip r then
    if evaluate target last tail is Some t then Some (low (width last xs) (zext (width last xs - width last tail) t)) else None
 else None else None else None.
Section Proofs.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (phase:LoFormalExpr.LoFormalExpr.formal_phase)
 (s:Store.t) (te:TE.env) (src:VarOrder.T) (last:footer).
Hypothesis Word : TE.vtyp src te = Fuint 64.
Hypothesis bound:hi<64.
Hypothesis excluded:extract hi lo (Store.acc src s)<>bad.
Lemma miss target r:
 bounded r -> target=low 64 (andB (Store.acc src s) query) ->
 apart target r || skip r ->
 padded 64 (tag r) != low 64 (andB (Store.acc src s) (padded 64 (mask r))).
Proof.
 move=> /andP[M _] Pattern /orP[Bad|/andP[/eqP Mask /eqP Tag]].
 - have Size:size (padded 64 (mask r)) = 64 by rewrite /padded size_zext addnC subnK.
   exact (DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 64 (Store.acc src s)
   query (padded 64 (mask r)) target (padded 64 (tag r)) Valid Size Bad (introT eqP Pattern)).
 - apply/negP=> /eqP Hit. apply excluded.
   exact (Logic.eq_trans (DecoderMaskExtract.fitted_masked_match_field hi lo 64 _ _ _ bound Mask Hit) Tag).
Qed.
Theorem priority xs target word :
 equations choices phase s te src last xs -> target = low 64 (andB (Store.acc src s) query) ->
 evaluate target last xs = Some word -> Store.acc (root last xs) s = word.
Proof.
 move=> H Pattern. elim: xs H word => [|r tail IH] H word //.
 cbn [evaluate]. case Bound:(bounded r); last discriminate.
 have T:=tested choices phase s te src last Word _ _ H Bound. have V:=select choices phase s te src last _ _ H. rewrite T in V.
 case Hit:(same target r).
 - move/andP:Hit=>[/eqP Mask /eqP Tag]. unfold padded in Mask,Tag,V. rewrite -Tag -Mask -Pattern eqxx in V.
   move=> Eq. exact (Logic.eq_trans V (congr1 (fun t => odflt word t) Eq)).
 case Bad:(apart target r || skip r);last discriminate.
 have Miss:=miss target r Bound Pattern Bad.
 rewrite (negbTE Miss) in V.
 case Eval:(evaluate target last tail)=>[v|]; last discriminate.
 rewrite (IH (rest choices phase s te src last _ _ H) v Eval) in V.
 move=> Eq. exact (Logic.eq_trans V (congr1 (fun t => odflt word t) Eq)).
Qed.
End Proofs.
End Decode.
Print Assumptions priority.
End RFJointWBPriority.
