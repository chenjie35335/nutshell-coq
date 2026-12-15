From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCCWordArithmeticCapture ReferenceCSUBWSourceFields ReferenceCADDWSourceFields ReferenceCSUBWGuardExclusion ReferenceCADDWGuardExclusion.
Module IMCCWordArithmeticReferencePattern.



Definition row op:=match op with IMCCWordArithmeticCapture.IMCCWordArithmeticCapture.CSubw=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511|IMCCWordArithmeticCapture.IMCCWordArithmeticCapture.CAddw=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23665 end.
Definition pattern op word:=andB(low 32 word)(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32(row op))=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.literal32(row op).
Lemma from_low_match op word:pattern op word ->IMCCWordArithmeticCapture.IMCCWordArithmeticCapture.pattern op word.
Proof. destruct op;[exact(ReferenceCSUBWSourceFields.ReferenceCSUBWSourceFields.pattern_from_low_match word)|exact(ReferenceCADDWSourceFields.ReferenceCADDWSourceFields.pattern_from_low_match word)]. Qed.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem active_instruction op:
 is_zero(Store.acc(IMCCWordArithmeticCapture.IMCCWordArithmeticCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof. destruct op;[exact(ReferenceCSUBWSourceFields.ReferenceCSUBWSourceFields.active_instruction view)|exact(ReferenceCADDWSourceFields.ReferenceCADDWSourceFields.active_instruction view)]. Qed.
Theorem selected_pattern op:
 is_zero(Store.acc(IMCCWordArithmeticCapture.IMCCWordArithmeticCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 pattern op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[_ Decode]:=active_instruction op Active.
 destruct op.
 - have Match:=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511 view ReferenceCSUBWGuardExclusion.ReferenceCSUBWGuardExclusion.selected_member Active. by rewrite Decode in Match.
 - have Match:=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23665 view ReferenceCADDWGuardExclusion.ReferenceCADDWGuardExclusion.selected_member Active. by rewrite Decode in Match.
Qed.
End Actual.
End IMCCWordArithmeticReferencePattern.
