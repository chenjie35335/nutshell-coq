From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CControlCaptureDestination CControlCaptureModes CControlReferencePatterns RVCGuardLow32 IMCCControlCapture ADDRecordedWritebackFields CheckerBitwiseControlPacket JALRCaptureWritebackFields ReferenceLUIGuardExclusion ReferenceJALRInstructionFields JALRPatternBits.
Module CJALRRecordedWritebackFields.
Theorem same_owner_selected_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue_store:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->stores owner=Some issue_store ->
 is_zero(Store.acc 26790%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue_store)=from_nat 3 0 ->
 Store.acc 8332%num issue_store=from_nat 5 1 /\
 Store.acc 8333%num issue_store=[::true] /\Store.acc 8337%num issue_store=from_nat 3 0.
Proof.
 move=>Slot At Active Selected.
 have[enqueue[source[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=ADDRecordedWritebackFields.ADDRecordedWritebackFields.recorded_fields choices k states tokens stores History owner issue_store At.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 destruct Capture as[o[i[s[origins[source_view[Prefix[Same Captured]]]]]]]. subst source.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view))in Instruction.
 have[Valid Decode]:=CControlReferencePatterns.CControlReferencePatterns.active_instruction view CControlCaptureDecode.CControlCaptureDecode.O.CJALR Active.
 have Pattern:=CControlReferencePatterns.CControlReferencePatterns.decoded_pattern view CControlCaptureDecode.CControlCaptureDecode.O.CJALR Active.
 rewrite Decode Instruction in Pattern.
 rewrite /IMCCControlCapture.IMCCControlCapture.pattern /CControlCaptureDecode.CControlCaptureDecode.O.pattern /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction MscratchInstructionFields.MscratchInstructionFields.checker_expression_low RVCGuardLow32.RVCGuardLow32.guard_low32 in Pattern.
 change(is_true(IMCCControlCapture.IMCCControlCapture.pattern CControlCaptureDecode.CControlCaptureDecode.O.CJALR(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)))))in Pattern.
 apply(proj1(IMCCControlCapture.IMCCControlCapture.pattern_fit CControlCaptureDecode.CControlCaptureDecode.O.CJALR _))in Pattern.
 have InputFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))=from_nat 3 0.
 { move:Selected. by rewrite FU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. }
 have[Clear _]:=CControlCaptureModes.CControlCaptureModes.register_modes source_view CControlCaptureDecode.CControlCaptureDecode.O.CJALR (or_intror(erefl _)) Pattern InputFU.
 have Destination:=CControlCaptureDestination.CControlCaptureDestination.actual_destination source_view CControlCaptureDecode.CControlCaptureDecode.O.CJALR Pattern Clear.
 have Enable:=CControlCaptureDestination.CControlCaptureDestination.actual_write_port source_view CControlCaptureDecode.CControlCaptureDecode.O.CJALR Pattern Clear.
 rewrite Destination in RD. change(Store.acc 8332%num issue_store=from_nat 5 1)in RD.
 rewrite Enable in WEN. change(Store.acc 8333%num issue_store=[::true])in WEN.
 rewrite InputFU in FU. exact(conj RD(conj WEN FU)).

Qed.
End CJALRRecordedWritebackFields.
