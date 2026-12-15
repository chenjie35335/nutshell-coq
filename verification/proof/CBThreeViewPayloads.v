From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CBRecordedImmediate CBRecordedFunction CBranchSourceFields CControlReferencePatterns CControlImmediateAgreement EXRecordedBranchImmediate BranchALUInputSources EXFunctionPacketOrigin EXFunctionJointHistory EXFunctionFUHistory ReferenceCBImmediate CBRecordedOperands.
Module CBThreeViewPayloads.












Lemma immediate_low32 word:NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b(low 32 word)=NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b word.
Proof. unfold NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b,NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b_payload. rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low;reflexivity. Qed.
Lemma immediate_fit word:NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)=NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b word.
Proof. unfold NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b,NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b_payload. rewrite !DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64;reflexivity. Qed.
Section Actual.
Context choices cycle states (tokens:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)(stores:nat->option Store.t) previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)(owner:nat)(op:NutProof.CControlCaptureDecode.CControlCaptureDecode.O.operation).
Hypothesis Cases:NutProof.DUTCBranchCaptureFunction.DUTCBranchCaptureFunction.branch_op op.
Hypothesis History:NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores.
Hypothesis Slot:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner.
Hypothesis Unit:Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 3 0.
Hypothesis Active:is_zero(Store.acc(NutProof.IMCCControlCapture.IMCCControlCapture.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false.
Lemma pattern:NutProof.CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)).
Proof. exact(CControlReferencePatterns.CControlReferencePatterns.three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference op Active). Qed.
Lemma packet:exists issue,stores owner=Some issue /\NutProof.CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 8378%num issue) /\Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8378%num issue) /\firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0.
Proof.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices cycle states tokens stores History owner Slot.
 have[words[Words Projection]]:=NutProof.EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices cycle states tokens stores History.
 have[Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices cycle states tokens words Words _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root dut).
 have Word:=Instructions owner Slot. rewrite(Projection owner)At in Word. cbn[NutProof.EXFunctionHistory.EXFunctionHistory.field_value]in Word.
 have Pattern:=pattern. rewrite Word in Pattern. apply(proj1(NutProof.IMCCControlCapture.IMCCControlCapture.pattern_fit op _))in Pattern.
 have PacketFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle states tokens stores History _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root dut)owner Slot.
 rewrite At in PacketFU. cbn[NutProof.EXFunctionHistory.EXFunctionHistory.field_value]in PacketFU.
 exists issue. split;first exact At. split;first exact Pattern. split;first exact Word. by rewrite -PacketFU Unit.
Qed.
Theorem actual_function:Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7(NutProof.DUTCBranchCaptureFunction.DUTCBranchCaptureFunction.code(NutProof.DUTCBranchCaptureFunction.DUTCBranchCaptureFunction.index op)).
Proof. exact(CBRecordedFunction.CBRecordedFunction.same_owner_ex_function choices cycle states tokens stores previous inputs dut owner op Cases History Slot pattern Unit). Qed.
Theorem actual_instruction_low2:extract 1 0(Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))=[::true;false].
Proof.
 have[issue[At[Pattern[Word InputFU]]]]:=packet.
 rewrite(BranchALUInputSources.BranchALUInputSources.instruction dut)Word ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:2<=64)).
 exact(CBranchSourceFields.CBranchSourceFields.low_two op _ Cases Pattern).
Qed.
Theorem actual_immediate:Store.acc 41576%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 have[issue[At[Pattern[Word InputFU]]]]:=packet.
 have Recorded:=CBRecordedImmediate.CBRecordedImmediate.recorded choices cycle states tokens stores History owner issue op Cases At Pattern InputFU.
 have Current:=EXRecordedBranchImmediate.EXRecordedBranchImmediate.same_owner choices cycle states tokens stores History previous inputs dut owner issue Slot At.
 have RefImm:Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)=NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)).
 { have Imm:Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)=NutProof.ReferenceCBImmediate.ReferenceCBImmediate.offset(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)).
 { destruct Cases as[Case|Case];subst op;first[exact(NutProof.ReferenceCBImmediate.ReferenceCBImmediate.actual_immediate reference ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ Active)|exact(NutProof.ReferenceCBImmediate.ReferenceCBImmediate.actual_immediate reference ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ Active)]. }
 by rewrite Imm CControlImmediateAgreement.CControlImmediateAgreement.branch_offset. }
 have Width:size(NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b(Store.acc 8378%num issue))=64.
 { rewrite -NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50057 _). }
 rewrite Current Recorded(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width)RefImm (CControlReferencePatterns.CControlReferencePatterns.three_view_instruction choices _ _ _ _ _ _ _ _ _ _ dut middle reference op Active)immediate_low32 Word immediate_fit. reflexivity.
Qed.
End Actual.
Print Assumptions actual_function.
Print Assumptions actual_instruction_low2.
Print Assumptions actual_immediate.
End CBThreeViewPayloads.
