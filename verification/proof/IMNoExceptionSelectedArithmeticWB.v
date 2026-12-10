From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionArithmeticFU LoadSynchronizedReceiptExecution EXFunctionPacketOrigin EXFunctionJointHistory EXFunctionHistoryRaw EXMemoryPendingFlowExecution EXMemoryRequestPipelineOwner ReferenceMInstructionThreeViews ReferenceMInstructionFields WordAddCaptureCausality CSRResetBubbles MscratchPhaseControl WBUControlFields RFPhaseMixedMAllCAddiwTrace WordAddCausalMixedStep MInstructionCausalMixedStep.
Module IMNoExceptionSelectedArithmeticWB.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Point:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module E:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module Trace:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module FU:=IMNoExceptionArithmeticFU.IMNoExceptionArithmeticFU.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module MF:=ReferenceMInstructionFields.ReferenceMInstructionFields.
Module W:=WordAddCaptureCausality.WordAddCaptureCausality.
Section Actual.
Context choices inputs initial current records
 (Execution:S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records).
Hypothesis Init:R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Let dut:=Point.actual choices current.
Let k:=Point.cycle choices current.
Let tokens:=Point.tokens choices current.
Let stores:=Point.stores choices current.
Let states:=Point.states choices current.
Let previous:=Point.previous choices current.
Let edge_inputs:=Point.inputs choices current.
Lemma actual_trace:Trace.history Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores(Point.entry choices current)(Point.labels choices current)(Point.cache choices current)(Point.query choices current)(Point.output choices current).
Proof.
 exact(E.projects_trace Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states dut tokens stores(Point.entry choices current)(Point.labels choices current)(Point.cache choices current)(Point.query choices current)(Point.output choices current)(S.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Execution)).
Qed.
Lemma actual_origin:H.origin_history choices k states tokens stores.
Proof.
 have Pipeline:=Trace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ actual_trace.
 exact(EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline).
Qed.
Lemma owner_word owner issue:T.ex_token tokens=Some owner ->stores owner=Some issue ->Store.acc 7678%num(A.lane_store dut)=C.fit(Fuint 64)(Store.acc 8378%num issue).
Proof.
 move=>Slot At.
 have[words[Words Projection]]:=H.history_instruction_projection choices k states tokens stores actual_origin.
 have[EX _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words(V.view_state dut)(V.view_root dut).
 have Word:=EX owner Slot. rewrite(Projection owner)At in Word. cbn[H.field_value]in Word. exact Word.
Qed.
Lemma selected_gates middle_inputs middle_states reference_inputs reference_states
 (middle:V.edge_view choices(F.Cycle k.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle k.+2)middle_states reference_inputs reference_states):
 is_zero(Store.acc 9772%num(A.lane_store reference))=false ->
 is_zero(Store.acc 1297%num(A.lane_store dut))=true /\
 is_zero(Store.acc 7951%num(A.lane_store dut))=true /\
 is_zero(Store.acc 8256%num(A.lane_store dut))=false.
Proof.
 move=>Valid.
 have Formula:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Gates:is_zero(Store.acc 41544%num(A.lane_store middle)) &&
 (is_zero(Store.acc 41544%num(A.lane_store dut)) && is_zero(Store.acc 8320%num(A.lane_store dut)) && ~~is_zero(Store.acc 8256%num(A.lane_store dut)))=true.
 { case Test:(is_zero(Store.acc 41544%num(A.lane_store middle)) &&
 (is_zero(Store.acc 41544%num(A.lane_store dut)) && is_zero(Store.acc 8320%num(A.lane_store dut)) && ~~is_zero(Store.acc 8256%num(A.lane_store dut))));first reflexivity.
 rewrite Test in Formula. rewrite Formula in Valid. discriminate Valid. }
 move/andP:Gates=>[_ Rest]. move/andP:Rest=>[Both Consume]. move/andP:Both=>[Reset Flush].
 have[FlushEqual _]:=MscratchPhaseControl.MscratchPhaseControl.csr_flush_equal_and_width dut.
 split;first by rewrite -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal dut).
 split;first by rewrite FlushEqual.
 exact(negbTE Consume).
Qed.

Theorem m_selected_wb_fu middle_inputs middle_states reference_inputs reference_states
 (middle:V.edge_view choices(F.Cycle k.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 T.ex_token tokens=Some owner ->is_zero(Store.acc(MF.guard op)(A.lane_store reference))=false ->Store.acc 7879%num(A.lane_store middle)=from_nat 3 2.
Proof.
 move=>Slot Selected.
 have[Valid _]:=MF.active_instruction reference op Selected.
 have[Reset[Flush Consume]]:=selected_gates middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores actual_origin owner Slot.

 have Pattern:=ReferenceMInstructionThreeViews.ReferenceMInstructionThreeViews.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference op Selected.
 rewrite(owner_word owner issue Slot At)in Pattern. apply(proj1(MInstructionSourceFields.MInstructionSourceFields.pattern_fit op _))in Pattern.
 have Normal:=FU.m_normal_fu Q.LoadQueue choices inputs initial k states tokens stores(Point.entry choices current)(Point.labels choices current)(Point.cache choices current)(Point.query choices current)(Point.output choices current)previous edge_inputs dut owner issue Init Domain actual_trace Slot At Reset Flush op Pattern.
 have[Captured _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(F.Cycle k)(F.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 rewrite Captured Normal. reflexivity.
Qed.
Theorem word_add_selected_wb_fu middle_inputs middle_states reference_inputs reference_states
 (middle:V.edge_view choices(F.Cycle k.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 T.ex_token tokens=Some owner ->is_zero(Store.acc(W.guard op)(A.lane_store reference))=false ->Store.acc 7879%num(A.lane_store middle)=from_nat 3 0.
Proof.
 move=>Slot Selected.
 have[Valid _]:=W.active_fields reference op Selected.
 have[Reset[Flush Consume]]:=selected_gates middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores actual_origin owner Slot.

 have Pattern:=W.selected_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference op Selected.
 rewrite(owner_word owner issue Slot At)in Pattern. apply(proj1(W.pattern_fit op _))in Pattern.
 have Normal:=FU.word_add_normal_fu Q.LoadQueue choices inputs initial k states tokens stores(Point.entry choices current)(Point.labels choices current)(Point.cache choices current)(Point.query choices current)(Point.output choices current)previous edge_inputs dut owner issue Init Domain actual_trace Slot At Reset Flush op Pattern.
 have[Captured _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(F.Cycle k)(F.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 rewrite Captured Normal. reflexivity.
Qed.
Theorem word_add_selected_policy middle_inputs middle_states reference_inputs reference_states
 (middle:V.edge_view choices(F.Cycle k.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 T.ex_token tokens=Some owner ->is_zero(Store.acc(W.guard op)(A.lane_store reference))=false ->
 RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k.+1(A.lane_store middle)(A.lane_store reference).
Proof.
 move=>Slot Selected.
 have Normal:=word_add_selected_wb_fu middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected.
 do 17 left.
 exact(WordAddCausalMixedStep.WordAddCausalMixedStep.selected_normal_included k.+1(A.lane_store middle)(A.lane_store reference)op Selected Normal).
Qed.
Theorem m_selected_policy middle_inputs middle_states reference_inputs reference_states
 (middle:V.edge_view choices(F.Cycle k.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 T.ex_token tokens=Some owner ->is_zero(Store.acc(MF.guard op)(A.lane_store reference))=false ->
 (Store.acc 15936%num(A.lane_store reference)=from_nat 5 0 \/MInstructionCausalMixedStep.MInstructionCausalMixedStep.reference_compatible op(A.lane_store reference)) ->
 RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k.+1(A.lane_store middle)(A.lane_store reference).
Proof.
 move=>Slot Selected[Zero|Compatible].
 - do 19 left. right. exists op. exact(conj Selected Zero).
 - have Normal:=m_selected_wb_fu middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected.
   do 21 left.
   exact(MInstructionCausalMixedStep.MInstructionCausalMixedStep.selected_event_included k.+1(A.lane_store middle)(A.lane_store reference)op Selected Normal Compatible).
Qed.
End Actual.
Print Assumptions m_selected_wb_fu.
Print Assumptions word_add_selected_wb_fu.
End IMNoExceptionSelectedArithmeticWB.
