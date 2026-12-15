From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCCArithmeticCapture ReferenceCSUBSourceFields ReferenceCAddiwSelection.
Module IMCCArithmeticReferencePattern.





Definition pattern op word:=match op with
 IMCCArithmeticCapture.IMCCArithmeticCapture.CSub=>andB(low 32 word)(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25100)=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.literal32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25100
 |IMCCArithmeticCapture.IMCCArithmeticCapture.CAddiw=>andB(low 32 word)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 ReferenceCAddiwSelection.ReferenceCAddiwSelection.row)=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 ReferenceCAddiwSelection.ReferenceCAddiwSelection.row end.
Lemma from_low_match op word:pattern op word ->IMCCArithmeticCapture.IMCCArithmeticCapture.pattern op word.
Proof. destruct op;[exact(ReferenceCSUBSourceFields.ReferenceCSUBSourceFields.pattern_from_low_match word)|exact(ReferenceCAddiwSelection.ReferenceCAddiwSelection.from_low_match word)]. Qed.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem active_instruction op:
 is_zero(Store.acc(IMCCArithmeticCapture.IMCCArithmeticCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof. destruct op;[exact(ReferenceCSUBSourceFields.ReferenceCSUBSourceFields.active_instruction view)|exact(ReferenceCAddiwSelection.ReferenceCAddiwSelection.active_instruction view)]. Qed.
Theorem selected_pattern op:
 is_zero(Store.acc(IMCCArithmeticCapture.IMCCArithmeticCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 pattern op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[_ Decode]:=active_instruction op Active.
 destruct op.
 - have Match:=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25100 view ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.selected_member Active. by rewrite Decode in Match.
 - have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern ReferenceCAddiwSelection.ReferenceCAddiwSelection.row view ReferenceCAddiwSelection.ReferenceCAddiwSelection.row_member(ReferenceCAddiwSelection.ReferenceCAddiwSelection.selected_compare view Active). by rewrite Decode in Match.
Qed.
End Actual.
End IMCCArithmeticReferencePattern.
