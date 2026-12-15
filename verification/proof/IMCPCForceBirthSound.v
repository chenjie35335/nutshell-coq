From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCPCConcreteCausalLedger IMCCaptureControlFacts IMCPCFetchSourceFields IMCPCForcePhysicalCompatibility.
Module IMCPCForceBirthSound.
Theorem actual_compatible choices initial whole parent records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.force_shape(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ForceUpper(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)) ->
 low 39(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))=
 low 39(IMCPCFetchSourceFields.IMCPCFetchSourceFields.crossing_pc choices parent).
Proof.
 move=>Run Capture[Ordinary[State[Offset[Branch Force]]]]Compatible.
 have[_[_[_[Mask _]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole parent records Run Capture.
 have Physical:=IMCPCForcePhysicalCompatibility.IMCPCForcePhysicalCompatibility.actual_compatible choices initial whole parent records Run State Offset Mask Compatible.
 change(low 39(low 39(LoFirrtl.addB_ext(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)))(from_nat 3 4)))=low 39(IBFExtraPNPCCrossingCompatibility.IBFExtraPNPCCrossingCompatibility.crossing_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent))).
 rewrite(low_low _ (leqnn 39)). exact Physical.
Qed.
End IMCPCForceBirthSound.
