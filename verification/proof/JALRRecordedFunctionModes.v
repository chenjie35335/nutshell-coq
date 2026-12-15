From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require JALRCaptureFunctionModes JALRActualResolvedTarget ReferenceJALRThreeViewFields RecordedIssuePCImmediatePacket JALRPatternBits JALRCaptureFunctionFields EXFunctionFUHistory EXFunctionHistoryRaw EXFunctionJointHistory EXRecordedALUOperands.
Module JALRRecordedFunctionModes.






Theorem selected_recorded choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue:
 stores owner=Some issue ->JALRInstructionClassDecode.JALRInstructionClassDecode.pattern(Store.acc 8378%num issue) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 ->
 exists enqueue source,
 enqueue<owner /\DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 JALRInstructionClassDecode.JALRInstructionClassDecode.pattern(Store.acc 3388%num source) /\is_zero(Store.acc 50659%num source)=true /\
 exists f,LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7(JALRActualResolvedTarget.JALRActualResolvedTarget.code f).
Proof.
 move=>At Pattern InputFU.
 have[enqueue[source[Earlier[Capture[PacketPC[Payload[InputFunction[PacketFU Fields]]]]]]]]:=RecordedIssuePCImmediatePacket.RecordedIssuePCImmediatePacket.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl.
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 rewrite Word in Pattern. apply(proj1(JALRPatternBits.JALRPatternBits.pattern_fit _))in Pattern.
 rewrite PacketFU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in InputFU.
 have Saved:=Capture.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 have[Clear[f Mode]]:=JALRCaptureFunctionModes.JALRCaptureFunctionModes.normal_modes capture(JALRCaptureFunctionFields.JALRCaptureFunctionFields.base_fields capture Pattern)InputFU.
 exists enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store capture). split;first exact Earlier. split;first exact Saved.
 split;first exact Pattern. split;first exact Clear.
 exists f. by rewrite InputFunction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem same_owner_ex_function choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 JALRInstructionClassDecode.JALRInstructionClassDecode.pattern(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->
 exists f,Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(JALRActualResolvedTarget.JALRActualResolvedTarget.code f).
Proof.
 move=>History Slot Pattern FU.
 have[issue[ex1[wb1[ex2[wb2[At Rest]]]]]]:=EXRecordedALUOperands.EXRecordedALUOperands.same_owner_operands choices k states tokens stores History previous inputs view owner Slot.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have CurrentWord:=Instructions owner Slot. rewrite(Projection owner)At in CurrentWord.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in CurrentWord.
 rewrite CurrentWord in Pattern. apply(proj1(JALRPatternBits.JALRPatternBits.pattern_fit _))in Pattern.
 have PacketFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices k states tokens stores History _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in PacketFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in PacketFU.
 have InputFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 by rewrite -PacketFU FU.
 have[enqueue[source[Earlier[Capture[Raw[Clear[f Mode]]]]]]]:=selected_recorded choices k states tokens stores History owner issue At Pattern InputFU.
 have Function:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices k states tokens stores History _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in Function. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Function.
 exists f. by rewrite Function Mode.
Qed.
Print Assumptions same_owner_ex_function.
Theorem selected_three_view_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc 32893%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 exists f,Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7(JALRActualResolvedTarget.JALRActualResolvedTarget.code f).
Proof.
 move=>History Owner Unit Selected.
 have Pattern:=ReferenceJALRThreeViewFields.ReferenceJALRThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected.
 exact(same_owner_ex_function choices cycle states tokens stores previous inputs dut owner History Owner Pattern Unit).
Qed.
Print Assumptions selected_three_view_function.
End JALRRecordedFunctionModes.
