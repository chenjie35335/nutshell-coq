From NutProof Require IMCExceptionOrdinaryExistingArithmeticWB.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExistingArithmeticRows IMCExistingArithmeticSelectedFU DUTPMPIMCStrictRun RFPhaseMixedMAllCShiftTrace RFPhaseCShiftPolicy.
From NutProof Require RFPhaseCAddiNormalLocalStep RFPhaseCLINormalLocalStep RFPhaseCLUINormalLocalStep RFPhaseCSRLINormalLocalStep RFPhaseCSRAINormalLocalStep RFPhaseCAndiNormalLocalStep RFPhaseCSLLINormalLocalStep RFPhaseCRegisterAddNormalLocalStep.
Module IMCExceptionOrdinaryExistingArithmeticJointStep.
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
 is_zero(Store.acc(IMCExistingArithmeticRows.IMCExistingArithmeticRows.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state reference).
Proof.
 move=>E1 E2 Checker Selected Reset IH.
 have Normal:=@IMCExceptionOrdinaryExistingArithmeticWB.IMCExceptionOrdinaryExistingArithmeticWB.selected_wb_fu choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op E1 E2 Checker Selected.
 have[events Ledger]:=DUTPMPIMCStrictRun.DUTPMPIMCStrictRun.strict_ledger choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Execution.
 have Next:=ledger_next choices k previous edge_inputs states middle_inputs middle_states tokens stores events dut middle Ledger E1.
 destruct op.
 - exact(RFPhaseCAddiNormalLocalStep.RFPhaseCAddiNormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner E2 Checker Selected Reset Normal IH).
 - exact(RFPhaseCLINormalLocalStep.RFPhaseCLINormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner E2 Checker Selected Reset Normal IH).
 - exact(RFPhaseCLUINormalLocalStep.RFPhaseCLUINormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner E2 Checker Selected Reset Normal IH).
 - exact(RFPhaseCSRLINormalLocalStep.RFPhaseCSRLINormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner E2 Checker Selected Reset Normal IH).
 - exact(RFPhaseCSRAINormalLocalStep.RFPhaseCSRAINormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner E2 Checker Selected Reset Normal IH).
 - exact(RFPhaseCAndiNormalLocalStep.RFPhaseCAndiNormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner tt E2 Checker (erefl true) Selected Reset Normal IH).
 - exact(RFPhaseCSLLINormalLocalStep.RFPhaseCSLLINormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner E2 Checker Selected Reset Normal IH).
 - exact(RFPhaseCRegisterAddNormalLocalStep.RFPhaseCRegisterAddNormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner CRegisterAddSourceTags.CRegisterAddSourceTags.CMV E2 Checker Selected Reset Normal IH).
 - exact(RFPhaseCRegisterAddNormalLocalStep.RFPhaseCRegisterAddNormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner CRegisterAddSourceTags.CRegisterAddSourceTags.CADD E2 Checker Selected Reset Normal IH).
Qed.
End Actual.
End IMCExceptionOrdinaryExistingArithmeticJointStep.
