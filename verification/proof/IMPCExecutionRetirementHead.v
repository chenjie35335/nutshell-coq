From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMPCExecutionCoupledState IMPCExpectedCursorActualStep.
Module IMPCExecutionRetirementHead.
Module EC:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Theorem actual_head choices inputs initial before records
 (state:EC.coupled choices initial(Prefix.samples inputs)before) owner:
 S.execution choices initial(Prefix.samples inputs)before records ->
 E.retire_owner choices before=Some owner ->
 exists retired rest receipt,
 K.cells _ _ _ _ _(EC.joint _ _ _ _ state)=retired::rest /\
 J.cell_stage retired=J.Writeback owner /\
 E.actual_receipt choices before owner=Some receipt /\
 K.owners _ _ _ _ _(EC.joint _ _ _ _ state)owner=Some(J.capture_id retired,J.capture_store retired) /\
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices before)))=J.cell_pc retired.
Proof.
 move=>Run Retire.
 have WB:T.wb_token(P.tokens choices before)=Some owner.
 { unfold E.retire_owner in Retire.
   case Reset:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))))in Retire;last discriminate Retire.
   exact Retire. }
 have[c[rest[Cells[Stage PC]]]]:=K.writeback_source _ _ _ _ _(EC.joint _ _ _ _ state)owner WB.
 have Member:List.In c(K.cells _ _ _ _ _(EC.joint _ _ _ _ state)) by rewrite Cells;left.
 have[_[_[_[Source _]]]]:=K.live_sources _ _ _ _ _(EC.joint _ _ _ _ state)c Member.
 have Owner:J.cell_owner c=Some owner by rewrite/J.cell_owner Stage.
 have[receipt Receipt]:=IMPCExpectedCursorActualStep.IMPCExpectedCursorActualStep.actual_receipt_present choices inputs initial before records owner Run Retire.
 exists c,rest,receipt. exact(conj Cells(conj Stage(conj Receipt(conj(Source owner Owner)PC)))).
Qed.
Print Assumptions actual_head.
End IMPCExecutionRetirementHead.
