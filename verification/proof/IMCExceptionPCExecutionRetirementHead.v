From NutProof Require IMCExceptionExecutionFrame IMCExceptionJointTrapStep.
From NutProof Require FrontendIMCLegalInstructionDomain.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMCPCExecutionCoupledState WBIssueStoreOrigin IMNoExceptionSelectedArithmeticWB.
Module IMCExceptionPCExecutionRetirementHead.
Theorem actual_head choices inputs initial before records
 (state:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before) owner:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->
 exists retired rest receipt,
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ state)=retired::rest /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_stage retired=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Writeback owner /\
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt /\
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.owners _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ state)owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id retired,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store retired) /\
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc retired.
Proof.
 move=>Run Retire.
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
 { unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire.
   case Reset:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Retire;last discriminate Retire.
   exact Retire. }
 have[c[rest[Cells[Stage PC]]]]:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.writeback_source _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ state)owner WB.
 have Member:List.In c(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ state)) by rewrite Cells;left.
 have[_[_[_[Source _]]]]:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.live_sources _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ state)c Member.
 have Owner:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner by rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner Stage.
 have History:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial before records Run.
 have[issue At]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)History owner WB.
 have Present:exists receipt,IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt.
 { unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt. rewrite At. eexists;reflexivity. }
 have[receipt Receipt]:=Present.
 exists c,rest,receipt. exact(conj Cells(conj Stage(conj Receipt(conj(Source owner Owner)PC)))).
Qed.
End IMCExceptionPCExecutionRetirementHead.
