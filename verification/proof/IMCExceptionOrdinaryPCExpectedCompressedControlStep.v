From NutProof Require FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionOrdinaryLink IMCExceptionOrdinaryPCExpectedBranchStep IMCExceptionOrdinaryPCExpectedCJStep IMCExceptionOrdinaryPCExpectedRegisterJumpStep.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.

Module IMCExceptionOrdinaryPCExpectedCompressedControlStep.

Definition obligations choices before after expected last:=
 forall op:CControlCaptureDecode.CControlCaptureDecode.O.operation,IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation choices before after expected last(RVCFamilyGuards.RVCFamilyGuards.guard(CControlCaptureDecode.CControlCaptureDecode.O.family op)).
Theorem actual_obligations choices inputs initial before after records expected last:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 obligations choices before after expected last.
Proof.
 move=>Init Domain Past Link Eval Previous op. destruct op.
 - exact(IMCExceptionOrdinaryPCExpectedCJStep.IMCExceptionOrdinaryPCExpectedCJStep.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval).
 - exact(IMCExceptionOrdinaryPCExpectedBranchStep.IMCExceptionOrdinaryPCExpectedBranchStep.actual_obligation choices inputs initial before after records expected last CControlCaptureDecode.CControlCaptureDecode.O.CBEQZ (or_introl(erefl _)) Init Domain Past Link Eval Previous).
 - exact(IMCExceptionOrdinaryPCExpectedBranchStep.IMCExceptionOrdinaryPCExpectedBranchStep.actual_obligation choices inputs initial before after records expected last CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ (or_intror(erefl _)) Init Domain Past Link Eval Previous).
 - exact(IMCExceptionOrdinaryPCExpectedRegisterJumpStep.IMCExceptionOrdinaryPCExpectedRegisterJumpStep.actual_obligation choices inputs initial before after records expected last CControlCaptureDecode.CControlCaptureDecode.O.CJR (or_introl(erefl _)) Init Domain Past Link Eval Previous).
 - exact(IMCExceptionOrdinaryPCExpectedRegisterJumpStep.IMCExceptionOrdinaryPCExpectedRegisterJumpStep.actual_obligation choices inputs initial before after records expected last CControlCaptureDecode.CControlCaptureDecode.O.CJALR (or_intror(erefl _)) Init Domain Past Link Eval Previous).
Qed.
End IMCExceptionOrdinaryPCExpectedCompressedControlStep.
