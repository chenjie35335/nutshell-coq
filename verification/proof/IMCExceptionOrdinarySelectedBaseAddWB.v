From NutProof Require IMCExceptionOrdinaryBaseAddFU.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionArithmeticFU LoadSynchronizedReceiptExecution EXFunctionPacketOrigin EXFunctionJointHistory EXFunctionHistoryRaw EXMemoryPendingFlowExecution EXMemoryRequestPipelineOwner ReferenceMInstructionThreeViews ReferenceMInstructionFields WordAddCaptureCausality CSRResetBubbles MscratchPhaseControl WBUControlFields RFPhaseMixedMAllCAddiwTrace WordAddCausalMixedStep MInstructionCausalMixedStep.
From NutProof Require ReferenceADDINoExceptionUnblocked ReferenceADDThreeViewIndices ReferenceADDIThreeViewFields IMNoExceptionSelectedArithmeticWB IMBaseAddCapture IMRegisterArithmeticReferenceViews.

Module IMCExceptionOrdinarySelectedBaseAddWB.
Section Actual.
Context choices inputs initial current records
 (Execution:LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true).
Let dut:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current.
Let k:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current.
Let tokens:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current.
Let stores:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current.
Let states:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current.
Let previous:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current.
Let edge_inputs:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current.
Theorem selected_wb_fu middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc(IMBaseAddCapture.IMBaseAddCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->is_zero(Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true) ->is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 0.
Proof.
 move=>Slot Selected NoException RefReset.
 have Origin:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Execution.
 have Trace:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_trace choices inputs initial current records Execution.
 have Valid:=IMBaseAddCapture.IMBaseAddCapture.active_fields reference op Selected.
 have[Reset[Flush Consume]]:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.selected_gates choices current middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores Origin owner Slot.
 have Pattern:IMBaseAddCapture.IMBaseAddCapture.pattern op(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)).
 { destruct op.
 - exact(ReferenceADDThreeViewIndices.ReferenceADDThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - have Accept:=ReferenceADDINoExceptionUnblocked.ReferenceADDINoExceptionUnblocked.selected_unblocked reference Selected NoException RefReset.
   exact(ReferenceADDIThreeViewFields.ReferenceADDIThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected Accept).
 }
 have Word:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.owner_word choices inputs initial current records Execution owner issue Slot At.
 rewrite Word in Pattern. apply(proj1(IMBaseAddCapture.IMBaseAddCapture.pattern_fit op _))in Pattern.
 have Normal:=IMCExceptionOrdinaryBaseAddFU.IMCExceptionOrdinaryBaseAddFU.normal_fu MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k states tokens stores(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)previous edge_inputs dut owner issue Init Domain Trace Slot At Reset Flush op Pattern.
 have[Captured _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 rewrite Captured Normal. reflexivity.
Qed.
Theorem selected_allowed middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc(IMBaseAddCapture.IMBaseAddCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->is_zero(Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true) ->is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Slot Selected NoException RefReset.
 have Normal:=selected_wb_fu middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected NoException RefReset.
 destruct op.
 - do 38 left. right;right;left. exact(conj Selected(or_introl Normal)).
 - have Accept:=ReferenceADDINoExceptionUnblocked.ReferenceADDINoExceptionUnblocked.selected_unblocked reference Selected NoException RefReset.
   do 37 left. right. exact(conj Selected(conj Accept Normal)).
Qed.
End Actual.
End IMCExceptionOrdinarySelectedBaseAddWB.
