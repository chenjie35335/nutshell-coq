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
From NutFixed Require Import CSRPortPriority RFPortJointWBSkip CSRPortDecoderFault CSRPortDecoderOverride CSRPortDecoderPaths.
From NutFixed Require Import RFPortJointWBKind RFPortJointRegisterKind.
Module RFJointRegisterTags.
Import RFJointSignature RFJointSignatureMask RFJointWBMatch RFJointWBKind RFJointRegisterKind.
Definition tags:seq (VarOrder.T*(nat*nat)) := [::(50540%num,(2,15));
 (50666%num,(2,14));
 (50800%num,(2,13));
 (50926%num,(2,12));
 (51061%num,(2,8));
 (51185%num,(2,7));
 (51306%num,(2,6));
 (51438%num,(2,5));
 (51559%num,(2,4));
 (51691%num,(2,3));
 (51809%num,(2,2));
 (51932%num,(2,1));
 (52053%num,(2,0));
 (57825%num,(0,45));
 (57950%num,(0,37));
 (58074%num,(0,33));
 (58198%num,(0,40));
 (58323%num,(0,96));
 (60018%num,(0,7));
 (60135%num,(0,6));
 (60252%num,(0,13));
 (60372%num,(0,5));
 (60490%num,(0,4));
 (60607%num,(0,3));
 (60725%num,(0,2));
 (60845%num,(0,1));
 (60963%num,(0,8));
 (61080%num,(0,64))].
Definition codes out:= if List.find (fun item=>item.1==out) tags is Some r then r.2 else (7,127).
Definition fu out:=(codes out).1.
Definition op out:=(codes out).2.
Definition evaluate k z:=RFJointWBPriority.evaluate (query k) (hi (gate k)) (lo (gate k)) (bad (gate k))
 (target k) (D.bottom true z) (D.program true z).
Definition accepted k:=if sink k \in outputs then
 (evaluate k D.FU==Some (from_nat 3 (fu (sink k)))) &&
 (evaluate k D.Function==Some (from_nat 7 (op (sink k)))) else true.
Lemma coverage : all accepted columns.
Proof. vm_compute; reflexivity. Qed.
Lemma entries: map fst tags=outputs.
Proof. vm_compute; reflexivity. Qed.
Local Opaque columns outputs tags codes.
Section Runtime.
Context {choices phase states st te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma unit k v:
 List.In k columns -> pattern k (low 32 (Store.acc 83858%num s)) ->
 extract (hi (gate k)) (lo (gate k)) (low 32 (Store.acc 83858%num s))<>bad (gate k) ->
 evaluate k D.FU=Some v -> Store.acc 86123%num s=v.
Proof.
 move=> K /eqP H Ex Eval.
 have Size:=eqP (N.all_list_member _ _ _ _ sizes K).
 have Len:size (query k)=64 by rewrite /query size_zext Size.
 have Bound:hi (gate k)<64.
 { have B:=bound (gate k). rewrite addn1 in B. exact (leq_trans B (Logic.eq_refl true:32<=64)). }
 have Away:extract (hi (gate k)) (lo (gate k)) (Store.acc 83858%num s)<>bad (gate k).
 { unfold extract in Ex |- *. by rewrite (low_low _ (bound _)) in Ex. }
 have Head:CSRPortPriority.CSRPortPriority.root (D.bottom true D.FU) (D.program true D.FU)=86123%num
  by reflexivity.
 rewrite -Head.
 refine (RFJointWBPriority.priority _ _ _ _ Len choices phase _ te 83858%num (D.bottom true D.FU)
    (CheckerRows.CheckerRows.wire snap _ _ (D.wires true))
    Bound Away (D.program true D.FU) _ _ _ (lift _ _ _ Size H) Eval).
 move=> d e M. exact (CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (D.member true D.FU _ M)).
Qed.
Lemma operation k v:
 List.In k columns -> pattern k (low 32 (Store.acc 83858%num s)) ->
 extract (hi (gate k)) (lo (gate k)) (low 32 (Store.acc 83858%num s))<>bad (gate k) ->
 evaluate k D.Function=Some v -> Store.acc 86120%num s=v.
Proof.
 move=> K /eqP H Ex Eval.
 have Size:=eqP (N.all_list_member _ _ _ _ sizes K).
 have Len:size (query k)=64 by rewrite /query size_zext Size.
 have Bound:hi (gate k)<64.
 { have B:=bound (gate k). rewrite addn1 in B. exact (leq_trans B (Logic.eq_refl true:32<=64)). }
 have Away:extract (hi (gate k)) (lo (gate k)) (Store.acc 83858%num s)<>bad (gate k).
 { unfold extract in Ex |- *. by rewrite (low_low _ (bound _)) in Ex. }
 have Head:CSRPortPriority.CSRPortPriority.root (D.bottom true D.Function) (D.program true D.Function)=86120%num
  by reflexivity.
 rewrite -Head.
 refine (RFJointWBPriority.priority _ _ _ _ Len choices phase _ te 83858%num (D.bottom true D.Function)
    (CheckerRows.CheckerRows.wire snap _ _ (D.wires true))
    Bound Away (D.program true D.Function) _ _ _ (lift _ _ _ Size H) Eval).
 move=> d e M. exact (CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (D.member true D.Function _ M)).
Qed.
Theorem both k :
 List.In k columns -> sink k \in outputs ->
 pattern k (low 32 (Store.acc 83858%num s)) ->
 extract (hi (gate k)) (lo (gate k)) (low 32 (Store.acc 83858%num s))<>bad (gate k) ->
 Store.acc 86123%num s=from_nat 3 (fu (sink k)) /\
 Store.acc 86120%num s=from_nat 7 (op (sink k)).
Proof.
 move=> K Good Pat Avoid.
 have T:=N.all_list_member _ _ _ _ coverage K. rewrite /accepted Good in T.
 have /andP[/eqP A /eqP B]:=T.
 exact (conj (unit k _ K Pat Avoid A) (operation k _ K Pat Avoid B)).
Qed.
End Runtime.
Print Assumptions both.
End RFJointRegisterTags.
