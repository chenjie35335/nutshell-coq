From NutProof Require IMCExceptionOrdinaryRVCBitwiseSelectedControls IMCExceptionOrdinarySelectedControlEXFU.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMWeakPCFrontier RFPhaseCJALRNormalLocalStep DUTPMPIMCStrictRun CControlReferencePatterns IMNoExceptionSelectedArithmeticWB.
Module IMCExceptionOrdinaryCJALRJointStep.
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
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens))=Some owner ->
 is_zero(Store.acc 26790%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->
 IMWeakPCFrontier.IMWeakPCFrontier.low_frontier middle(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens) ->
 IMWeakPCFrontier.IMWeakPCFrontier.canonical39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state reference).
Proof.
 move=>EvalMiddle EvalReference Checker Selected Reset Frontier Canonical IH.
 have[events Ledger]:=DUTPMPIMCStrictRun.DUTPMPIMCStrictRun.strict_ledger choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Execution.
 have Next:=ledger_next choices k previous edge_inputs states middle_inputs middle_states tokens stores events dut middle Ledger EvalMiddle.
 have EX:=IMCExceptionOrdinaryRVCBitwiseSelectedControls.IMCExceptionOrdinaryRVCBitwiseSelectedControls.checker_owner_from_ex k(ActualRegisterLane.ActualRegisterLane.lane_store dut)(ActualRegisterLane.ActualRegisterLane.lane_store middle)tokens owner Checker.
 have Unit:=@IMCExceptionOrdinarySelectedControlEXFU.IMCExceptionOrdinarySelectedControlEXFU.selected_ex_fu choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner CControlCaptureDecode.CControlCaptureDecode.O.CJALR EX Selected.
 have[Valid _]:=CControlReferencePatterns.CControlReferencePatterns.active_instruction reference CControlCaptureDecode.CControlCaptureDecode.O.CJALR Selected.
 have[_[_ Consume]]:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.selected_gates choices current middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have[Captured _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 have Normal:Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 0 by rewrite Captured Unit.
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens)=Some owner.
 { change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens)else None)=Some owner)in Checker.
 case Gate:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)))in Checker;last discriminate Checker. exact Checker. }
 have Format:=proj2(IMWeakPCFrontier.IMWeakPCFrontier.observed_match_iff_canonical choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)states middle_inputs middle_states reference_inputs reference_states middle reference(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens)owner Frontier WB)Canonical.
 exact(RFPhaseCJALRNormalLocalStep.RFPhaseCJALRNormalLocalStep.normal_step choices k.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ Next middle reference owner EvalReference Checker Selected Reset Normal Format IH).

Qed.
End Actual.
End IMCExceptionOrdinaryCJALRJointStep.
