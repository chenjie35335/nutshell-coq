From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require RecordedIssueImmediateFunction CSRRegisterSourceKindRoute ADDFunctionFaultClear DUTIssueSelectedOperands.
From NutProof Require CStackImmediateReferenceValues CStackImmediatePacketPattern CStackImmediateRawSourceFields CStackImmediateLookup.
Module CStackImmediateRecordedRightOperand.



Theorem selected_immediate choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue ex2 wb2 op:
 stores owner=Some issue ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc(CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7 64 ->
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue)=Store.acc(CStackImmediateReferenceValues.CStackImmediateReferenceValues.immediate_node op)(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>At Slot Active Operation.
 have[enqueue[source[Earlier[Capture[Payload[InputFunction[InputFU Fields]]]]]]]:=RecordedIssueImmediateFunction.RecordedIssueImmediateFunction.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl. have Kind:=Fields 4 Logic.eq_refl.
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8102%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3348%num source))in Kind.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source)in Instruction.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Captured]]]]]]]. subst source.
 have Pattern:=CStackImmediatePacketPattern.CStackImmediatePacketPattern.capture_pattern choices phase previous inputs states _ _ _ _ view capture op Active Instruction.
 have Function:=Operation.
 rewrite InputFunction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function capture false)in Function.
 have Clear:=ADDFunctionFaultClear.ADDFunctionFaultClear.selected_add_fault_clear capture false Function.
 have[_ RawK2]:=CStackImmediateRawSourceFields.CStackImmediateRawSourceFields.normal_source_kinds capture op Pattern Clear.
 rewrite RawK2 in Kind. change(Store.acc 8102%num issue=[::true])in Kind.
 have Imm:=CStackImmediateLookup.CStackImmediateLookup.actual_immediate capture op Pattern.
 rewrite Imm in Payload.
 rewrite(CStackImmediateReferenceValues.CStackImmediateReferenceValues.actual_immediate view op Active)Instruction /DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand Kind.
 change(LoCircuit.LoCircuit.fit(Fuint 64)(low 64(Store.acc 8088%num issue))=CStackImmediateLookup.CStackImmediateLookup.immediate op(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture))).
   rewrite Payload.
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 have Size:=CStackImmediateReferenceValues.CStackImmediateReferenceValues.immediate_size op(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture)).
 rewrite -{1}Size. exact(low_size _).

Qed.
End CStackImmediateRecordedRightOperand.
