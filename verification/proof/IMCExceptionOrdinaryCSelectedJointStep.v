From NutProof Require IMCExceptionOrdinaryRVCBitwiseSelectedControls IMCExceptionOrdinarySelectedCArithmeticWB IMCExceptionOrdinarySelectedRVCBitwiseWB.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTPMPIMCStrictRun RFPhaseMixedMAllCAddiwTrace RFPhaseRVCNormalLocalStep RFPhaseCSUBNormalLocalStep RFPhaseCAddiwNormalLocalStep.
Module IMCExceptionOrdinaryCSelectedJointStep.
Inductive family:=Bitwise:ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.family->family|Arithmetic:IMCCArithmeticCapture.IMCCArithmeticCapture.operation->family.
Definition selected f store:Prop:=match f with
 Bitwise op=>DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported op=true /\is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard op)store)=false
 |Arithmetic op=>is_zero(Store.acc(IMCCArithmeticCapture.IMCCArithmeticCapture.guard op)store)=false end.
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
Theorem actual_policy middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner f:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens))=Some owner ->
 selected f(ActualRegisterLane.ActualRegisterLane.lane_store reference) ->RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Checker Selected. destruct f as[op|op].
 - destruct Selected as[Supported Active].
   exact(@IMCExceptionOrdinaryRVCBitwiseSelectedControls.IMCExceptionOrdinaryRVCBitwiseSelectedControls.selected_inherited_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Checker Supported Active).
 - have EX:=IMCExceptionOrdinaryRVCBitwiseSelectedControls.IMCExceptionOrdinaryRVCBitwiseSelectedControls.checker_owner_from_ex k(ActualRegisterLane.ActualRegisterLane.lane_store dut)(ActualRegisterLane.ActualRegisterLane.lane_store middle)tokens owner Checker.
   exact(@IMCExceptionOrdinarySelectedCArithmeticWB.IMCExceptionOrdinarySelectedCArithmeticWB.selected_inherited_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op EX Selected).
Qed.
Theorem selected_joint_step middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner f:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens))=Some owner ->
 selected f(ActualRegisterLane.ActualRegisterLane.lane_store reference) ->is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state reference).
Proof.
 move=>EvalMiddle EvalReference Checker Selected Reset IH.
 have[events Ledger]:=DUTPMPIMCStrictRun.DUTPMPIMCStrictRun.strict_ledger choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Execution.
 have Next:=ledger_next choices k previous edge_inputs states middle_inputs middle_states tokens stores events dut middle Ledger EvalMiddle.
 have EX:=IMCExceptionOrdinaryRVCBitwiseSelectedControls.IMCExceptionOrdinaryRVCBitwiseSelectedControls.checker_owner_from_ex k(ActualRegisterLane.ActualRegisterLane.lane_store dut)(ActualRegisterLane.ActualRegisterLane.lane_store middle)tokens owner Checker.
 destruct f as[op|op].
 - destruct Selected as[Supported Active].
   have Normal:=@IMCExceptionOrdinarySelectedRVCBitwiseWB.IMCExceptionOrdinarySelectedRVCBitwiseWB.selected_wb_fu choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Supported EX Active.
   exact(RFPhaseRVCNormalLocalStep.RFPhaseRVCNormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner op EvalReference Checker Supported Active Reset Normal IH).
 - have Normal:=@IMCExceptionOrdinarySelectedCArithmeticWB.IMCExceptionOrdinarySelectedCArithmeticWB.selected_wb_fu choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op EX Selected.
   destruct op.
   + exact(RFPhaseCSUBNormalLocalStep.RFPhaseCSUBNormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner EvalReference Checker Selected Reset Normal IH).
   + exact(RFPhaseCAddiwNormalLocalStep.RFPhaseCAddiwNormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner EvalReference Checker Selected Reset Normal IH).
Qed.
End Actual.
End IMCExceptionOrdinaryCSelectedJointStep.
