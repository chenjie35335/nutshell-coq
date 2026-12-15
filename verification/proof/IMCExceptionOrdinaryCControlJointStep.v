From NutProof Require IMCExceptionOrdinaryCJALRJointStep.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCNoExceptionCControlHoldJointStep.
Module IMCExceptionOrdinaryCControlJointStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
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
Theorem selected_joint_step middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens))=Some owner ->
 is_zero(Store.acc(IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->
 IMWeakPCFrontier.IMWeakPCFrontier.low_frontier middle(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens) ->
 (op=CControlCaptureDecode.CControlCaptureDecode.O.CJALR ->IMWeakPCFrontier.IMWeakPCFrontier.canonical39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state reference).
Proof.
 move=>EvalMiddle EvalReference Checker Selected Reset Frontier Canonical IH.
 destruct op.
 - exact(@IMCNoExceptionCControlHoldJointStep.IMCNoExceptionCControlHoldJointStep.selected_joint_step choices inputs initial current records Execution middle_inputs middle_states reference_inputs reference_states middle reference owner CControlCaptureDecode.CControlCaptureDecode.O.CJ ltac:(discriminate) EvalMiddle EvalReference Checker Selected Reset IH).
 - exact(@IMCNoExceptionCControlHoldJointStep.IMCNoExceptionCControlHoldJointStep.selected_joint_step choices inputs initial current records Execution middle_inputs middle_states reference_inputs reference_states middle reference owner CControlCaptureDecode.CControlCaptureDecode.O.CBEQZ ltac:(discriminate) EvalMiddle EvalReference Checker Selected Reset IH).
 - exact(@IMCNoExceptionCControlHoldJointStep.IMCNoExceptionCControlHoldJointStep.selected_joint_step choices inputs initial current records Execution middle_inputs middle_states reference_inputs reference_states middle reference owner CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ ltac:(discriminate) EvalMiddle EvalReference Checker Selected Reset IH).
 - exact(@IMCNoExceptionCControlHoldJointStep.IMCNoExceptionCControlHoldJointStep.selected_joint_step choices inputs initial current records Execution middle_inputs middle_states reference_inputs reference_states middle reference owner CControlCaptureDecode.CControlCaptureDecode.O.CJR ltac:(discriminate) EvalMiddle EvalReference Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryCJALRJointStep.IMCExceptionOrdinaryCJALRJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner EvalMiddle EvalReference Checker Selected Reset Frontier(Canonical(erefl _))IH).
Qed.
End Actual.
End IMCExceptionOrdinaryCControlJointStep.
