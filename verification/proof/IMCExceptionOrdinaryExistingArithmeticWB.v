From NutProof Require IMCExceptionOrdinaryExistingArithmeticNormalWB.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.

From NutProof Require IMCExistingArithmeticRows IMCExistingArithmeticSelectedFU DUTPMPIMCStrictRun RFPhaseMixedMAllCShiftTrace RFPhaseCShiftPolicy.
Module IMCExceptionOrdinaryExistingArithmeticWB.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma selected_policy k before after op:
 is_zero(Store.acc(IMCExistingArithmeticRows.IMCExistingArithmeticRows.guard op)after)=false ->Store.acc 7879%num before=from_nat 3 0 ->RFPhaseMixedMAllCShiftTrace.RFPhaseMixedMAllCShiftTrace.allowed k before after.
Proof.
 move=>Selected FU. destruct op.
 - left. do 4 left. right. exact(conj Selected FU).
 - left. do 5 left. right. exact(conj Selected FU).
 - left. do 3 left. right. exact(conj Selected FU).
 - right. exists RFPhaseCShiftPolicy.RFPhaseCShiftPolicy.CSRLI. exact(conj Selected FU).
 - right. exists RFPhaseCShiftPolicy.RFPhaseCShiftPolicy.CSRAI. exact(conj Selected FU).
 - left. left. right. exact(conj Selected FU).
 - right. exists RFPhaseCShiftPolicy.RFPhaseCShiftPolicy.CSLLI. exact(conj Selected FU).
 - left. do 6 left. right. exists CRegisterAddSourceTags.CRegisterAddSourceTags.CMV. exact(conj Selected FU).
 - left. do 6 left. right. exists CRegisterAddSourceTags.CRegisterAddSourceTags.CADD. exact(conj Selected FU).
Qed.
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
 is_zero(Store.acc(IMCExistingArithmeticRows.IMCExistingArithmeticRows.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 0.
Proof.
 exact(@IMCExceptionOrdinaryExistingArithmeticNormalWB.IMCExceptionOrdinaryExistingArithmeticNormalWB.selected_wb_fu choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op).

Qed.
Theorem actual_policy middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens))=Some owner ->
 is_zero(Store.acc(IMCExistingArithmeticRows.IMCExistingArithmeticRows.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 RFPhaseMixedMAllCShiftTrace.RFPhaseMixedMAllCShiftTrace.allowed k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>E1 E2 Checker Selected. apply(selected_policy k.+1 _ _ op Selected).
 exact(selected_wb_fu middle_inputs middle_states reference_inputs reference_states middle reference owner op E1 E2 Checker Selected).
Qed.
End Actual.
End IMCExceptionOrdinaryExistingArithmeticWB.
