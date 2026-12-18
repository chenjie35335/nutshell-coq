From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask RFPortJointField.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import RFPortJointWBMatch RFPortJointWBTable RFPortJointWBExtras RFPortJointSignatureExtras RFPortJointWBPriority CSRPortDecoderTable.
Module RFJointWBSkip.
Import RFJointSignature RFJointSignatureMask RFJointWBMatch.
Definition second (g:VarOrder.T):=(g==54719%num) || (g==54835%num).
Definition first (g:VarOrder.T):=(g==55697%num) || (g==56219%num).
Definition hi g:=if second g then 6 else 11.
Definition lo g:=if second g then 2 else 7.
Definition bad (g:VarOrder.T):=if second g || first g then zeros 5 else if g==55862%num then from_nat 5 2 else [::].
Definition answer k:=RFJointWBPriority.evaluate (query k) (hi (gate k)) (lo (gate k)) (bad (gate k))
 (target k) RFJointWBTable.bottom RFJointWBTable.table.
Local Opaque columns RFJointWBTable.table.
Lemma skip {choices phase states st te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states st te) g:
 let s:=C.current_values st in is_zero (Store.acc g s)=false ->
 extract (hi g) (lo g) (Store.acc 19145%num s)<>bad g.
Proof.
 move=> s Active. unfold hi,lo,bad,second,first.
 case:eqP=>[Eq|_];first by subst g;move=> H;rewrite (RFJointSignatureExtras.no_add snap H) in Active.
 case:eqP=>[Eq|_];first by subst g;move=> H;rewrite (RFJointWBExtras.no_mv snap H) in Active.
 case:eqP=>[Eq|_];first by subst g;move=> H;rewrite (RFJointWBExtras.no_addi snap H) in Active.
 case:eqP=>[Eq|_];first by subst g;move=> H;rewrite (RFJointWBExtras.no_jalr snap H) in Active.
 case:eqP=>[Eq|_];first by subst g;move=> H;rewrite (RFJointSignatureExtras.no_lui snap H) in Active.
 move=> E. have Impossible:=congr1 (@size bool) E. rewrite size_extract in Impossible. discriminate.
Qed.
Theorem selected {choices phase states st te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states st te)
 (k:column) v:
 let s:=C.current_values st in List.In k columns ->
 pattern k (low 32 (Store.acc 83858%num s)) ->
 extract (hi (gate k)) (lo (gate k)) (low 32 (Store.acc 83858%num s))<>bad (gate k) ->
 answer k=Some v -> Store.acc 85771%num s=v.
Proof.
 move=> s K /eqP H Ex Eval.
 have Size:=eqP (N.all_list_member _ _ _ _ sizes K).
 have Len:size (query k)=64 by rewrite /query size_zext Size.
 have Bound:hi (gate k)<64 by rewrite /hi;case:(second _).
 have Away:extract (hi (gate k)) (lo (gate k)) (Store.acc 83858%num s)<>bad (gate k).
 { unfold extract in Ex |- *. have B:hi (gate k)+1<=32 by rewrite /hi;case:(second _).
   by rewrite (low_low _ B) in Ex. }
 rewrite -RFJointWBTable.output.
 refine (RFJointWBPriority.priority _ _ _ _ Len choices phase _ te 83858%num RFJointWBTable.bottom
    (CheckerRows.CheckerRows.wire snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.wires true))
    Bound Away RFJointWBTable.table _ _ _ (lift _ _ _ Size H) Eval).
 move=> d e M. exact (CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (RFJointWBTable.member _ M)).
Qed.
Print Assumptions selected.
Print Assumptions skip.
End RFJointWBSkip.
