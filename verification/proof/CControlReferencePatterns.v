From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCCControlCapture ReferenceCJImmediate ReferenceCBPrimeSource ReferenceCRegisterJumpSourceIndex ReferenceCControlLegalityNodes ReferenceSLLWGuardExclusion CRegisterAddReferenceExclusion ActualBooleanAndFactors ReferenceImmediateMuxSemantics RVCGuardLow32 CSRResetBubbles WBUInstructionContract GeneralCommitObservation.
Module CControlReferencePatterns.
Definition row op:=ReferenceFrontendCControlGuards.ReferenceFrontendCControlGuards.reference_row(CControlCaptureDecode.CControlCaptureDecode.O.family op).
Lemma row_member op:List.In(row op)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. apply ReferenceFrontendCControlGuards.ReferenceFrontendCControlGuards.members. destruct op;cbn[ReferenceFrontendCControlGuards.ReferenceFrontendCControlGuards.families List.In];tauto. Qed.
Lemma matches_from_pattern op word:
 andB(low 32 word)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(row op) ->RVCInstructionPatterns.RVCInstructionPatterns.matches(RVCFamilyGuards.RVCFamilyGuards.row(CControlCaptureDecode.CControlCaptureDecode.O.family op))word.
Proof.
 move=>Match. unfold RVCInstructionPatterns.RVCInstructionPatterns.matches. apply/eqP.
 have Mask:RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(RVCFamilyGuards.RVCFamilyGuards.row(CControlCaptureDecode.CControlCaptureDecode.O.family op)))=zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))by destruct op;reflexivity.
 have Literal:RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(RVCFamilyGuards.RVCFamilyGuards.row(CControlCaptureDecode.CControlCaptureDecode.O.family op)))=zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(row op))by destruct op;reflexivity.
 have Width:size(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))= 32 by destruct op;reflexivity.
 have Keep:low 64(zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op)))=zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op)).
 { have Size:size(zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op)))=64 by rewrite size_zext Width. by rewrite -{1}Size low_size. }
 rewrite Mask Literal DecoderMaskProjection.DecoderMaskProjection.low_andB Keep
 (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ Width)Match. reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem active_instruction op:
 is_zero(Store.acc(IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof. destruct op;move=>Active.
 - exact(ReferenceCJImmediate.ReferenceCJImmediate.active_instruction view Active).
 - exact(ReferenceCBPrimeSource.ReferenceCBPrimeSource.active_instruction view ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ Active).
 - exact(ReferenceCBPrimeSource.ReferenceCBPrimeSource.active_instruction view ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ Active).
 - exact(ReferenceCRegisterJumpSourceIndex.ReferenceCRegisterJumpSourceIndex.active_instruction view ReferenceCRegisterJumpTarget.ReferenceCRegisterJumpTarget.CJR Active).
 - exact(ReferenceCRegisterJumpSourceIndex.ReferenceCRegisterJumpSourceIndex.active_instruction view ReferenceCRegisterJumpTarget.ReferenceCRegisterJumpTarget.CJALR Active).
Qed.
Lemma legal_fields op:
 is_zero(Store.acc(IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->RVCFamilyGuards.RVCFamilyGuards.legal_fields(CControlCaptureDecode.CControlCaptureDecode.O.family op)(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct op;move=>Active;try exact(erefl true).
 - have Member:=row_member CControlCaptureDecode.CControlCaptureDecode.O.CJR.
   have Compare:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.actual_type(row CControlCaptureDecode.CControlCaptureDecode.O.CJR)view 40421%num Member(or_introl(erefl _)).
   have[_ Partner]:=ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view 26805%num 40421%num 40420%num Compare(ReferenceCControlLegalityNodes.ReferenceCControlLegalityNodes.type_40420 view)(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(187,78)26805%num _ (erefl _)(erefl true))Active.
   rewrite(ReferenceCControlLegalityNodes.ReferenceCControlLegalityNodes.value_40420 view)in Partner.
   change(extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))!=zeros 5).
   by case Nonzero:(extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))!=zeros 5)in Partner|-*.
 - have Member:=row_member CControlCaptureDecode.CControlCaptureDecode.O.CJALR.
   have Compare:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.actual_type(row CControlCaptureDecode.CControlCaptureDecode.O.CJALR)view 40425%num Member(or_introl(erefl _)).
   have[_ Partner]:=ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view 26790%num 40425%num 40424%num Compare(ReferenceCControlLegalityNodes.ReferenceCControlLegalityNodes.type_40424 view)(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(187,70)26790%num _ (erefl _)(erefl true))Active.
   rewrite(ReferenceCControlLegalityNodes.ReferenceCControlLegalityNodes.value_40424 view)in Partner.
   change(extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))!=zeros 5).
   by case Nonzero:(extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))!=zeros 5)in Partner|-*.
Qed.
Theorem decoded_pattern op:
 is_zero(Store.acc(IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->IMCCControlCapture.IMCCControlCapture.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. apply/andP. split;last exact(legal_fields op Active).
 apply matches_from_pattern. exact(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(row op)view(row_member op)(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view(row op)(row_member op)Active)).
Qed.
End Actual.
Theorem three_view_instruction choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)(v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)op:
 is_zero(Store.acc(IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->
 Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)=low 32(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
Proof.
 move=>Active. have[Valid Instruction]:=active_instruction v2 op Active.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2.
 have Consume:is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false.
 { case E:(is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)));last reflexivity. rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have WB:=WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Consume.
 have Ref:=GeneralCommitObservation.reference_instruction_two_views_general choices p1 p2 s0 i1 s1 i2 s2 v1 v2.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 7920%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)))in Ref.
 rewrite Instruction Ref WB MscratchInstructionFields.MscratchInstructionFields.checker_expression_low !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite(low_low _ (erefl true:64<=64)). exact(low_low _ (erefl true:32<=64)).
Qed.
Theorem three_view_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)(v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)op:
 is_zero(Store.acc(IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->IMCCControlCapture.IMCCControlCapture.pattern op(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
Proof.
 move=>Active. have Pattern:=decoded_pattern v2 op Active.
 rewrite(three_view_instruction choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2 op Active)in Pattern.
 by rewrite/IMCCControlCapture.IMCCControlCapture.pattern/CControlCaptureDecode.CControlCaptureDecode.O.pattern RVCGuardLow32.RVCGuardLow32.guard_low32 in Pattern.
Qed.
End CControlReferencePatterns.
