From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCJStep IMCPCExpectedRegisterJumpStep IMCPCExpectedBranchStep.
Module IMCPCExpectedCompressedControlStep.













Definition obligations choices before after expected last:=
 forall op:NutProof.CControlCaptureDecode.CControlCaptureDecode.O.operation,NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation choices before after expected last(NutProof.RVCFamilyGuards.RVCFamilyGuards.guard(NutProof.CControlCaptureDecode.CControlCaptureDecode.O.family op)).
Theorem actual_obligations choices inputs initial before after records expected last:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 obligations choices before after expected last.
Proof.
 move=>Init Domain Past Link Eval Previous op. destruct op.
 - exact(IMCPCExpectedCJStep.IMCPCExpectedCJStep.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval).
 - exact(IMCPCExpectedBranchStep.IMCPCExpectedBranchStep.actual_obligation choices inputs initial before after records expected last NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CBEQZ (or_introl(erefl _)) Init Domain Past Link Eval Previous).
 - exact(IMCPCExpectedBranchStep.IMCPCExpectedBranchStep.actual_obligation choices inputs initial before after records expected last NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ (or_intror(erefl _)) Init Domain Past Link Eval Previous).
 - exact(IMCPCExpectedRegisterJumpStep.IMCPCExpectedRegisterJumpStep.actual_obligation choices inputs initial before after records expected last NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CJR (or_introl(erefl _)) Init Domain Past Link Eval Previous).
 - exact(IMCPCExpectedRegisterJumpStep.IMCPCExpectedRegisterJumpStep.actual_obligation choices inputs initial before after records expected last NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CJALR (or_intror(erefl _)) Init Domain Past Link Eval Previous).
Qed.
End IMCPCExpectedCompressedControlStep.
