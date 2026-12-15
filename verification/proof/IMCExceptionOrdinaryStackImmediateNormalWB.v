From NutProof Require IMCExceptionOrdinaryRVCBitwiseSelectedControls IMCExceptionOrdinarySelectedCompressedWB.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CStackImmediateSelectedWriteControls CStackImmediateRawSourceFields CStackImmediateReferenceSelection DUTPMPIMCStrictRun.
Module IMCExceptionOrdinaryStackImmediateNormalWB.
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
Theorem selected_wb_fu middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens))=Some owner ->
 is_zero(Store.acc(CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 0.
Proof.
 move=>EvalMiddle EvalReference Checker Selected.
 have[Valid _]:=CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.active_instruction reference op Selected.
 have Pattern:=CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.selected_raw_pattern reference op Selected Valid.
 have Low:=CStackImmediateRawSourceFields.CStackImmediateRawSourceFields.low_two op _ Pattern.
 have Compressed:low 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))!=ones 2.
 { rewrite Low. destruct op;reflexivity. }
 have EX:=IMCExceptionOrdinaryRVCBitwiseSelectedControls.IMCExceptionOrdinaryRVCBitwiseSelectedControls.checker_owner_from_ex k(ActualRegisterLane.ActualRegisterLane.lane_store dut)(ActualRegisterLane.ActualRegisterLane.lane_store middle)tokens owner Checker.
 have Not3:=@IMCExceptionOrdinarySelectedCompressedWB.IMCExceptionOrdinarySelectedCompressedWB.selected_wb_not_fu3 choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner EX Valid Compressed.
 have[events Ledger]:=DUTPMPIMCStrictRun.DUTPMPIMCStrictRun.strict_ledger choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Execution.
 have Next:=ledger_next choices k previous edge_inputs states middle_inputs middle_states tokens stores events dut middle Ledger EvalMiddle.
 have[issue[enqueue[source[_[_[_[Choice _]]]]]]]:=CStackImmediateSelectedWriteControls.CStackImmediateSelectedWriteControls.selected_controls choices k.+1 states middle_inputs middle_states reference_inputs reference_states(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store dut)stores)_ Next middle reference owner op EvalReference Checker Selected.
 case Clear:(is_zero(Store.acc 50659%num source))in Choice;first exact Choice.
 exfalso. exact(Not3 Choice).
Qed.
End Actual.
End IMCExceptionOrdinaryStackImmediateNormalWB.
