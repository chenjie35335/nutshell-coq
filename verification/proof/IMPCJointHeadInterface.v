From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMFetchActivePendingHistory IMFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCFNoCaptureSpan IMWeakPCFrontier IMNoExceptionExecutionDomain.
From NutProof Require IMPCJointInvariantDraft.
Module IMPCJointHeadInterface.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Import J.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Reach:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module Width:=IMWeakPCFrontier.IMWeakPCFrontier.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PH:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.

Record view choices initial whole(current:P.point choices):Type:={
 expected:bits;
 last_retired:option E.receipt;
 actual_effect_replay:E.replay choices initial whole current expected last_retired;
 expected_reference:E.reference_match choices current expected;
 cells:seq J.cell;
 writeback_source:J.wb_binding choices current cells;
 captured_head:is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->
 forall c rest,cells=c::rest ->J.cell_pc c=low 39 expected \/J.bad_cause c
}.
Theorem observed_writeback_pc choices initial whole current(state:view choices initial whole current)owner:
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->
 T.wb_token(P.tokens choices current)=Some owner ->
 J.wb_observed choices initial whole current owner ->
 (forall c,List.In c(cells _ _ _ _ state) ->J.observed_raw_compatibility choices initial whole current c) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices current)))=low 39(expected _ _ _ _ state).
Proof.
 move=>Reset Owner Observed Compatible.
 have[c[rest[Cells[Stage PC]]]]:=writeback_source _ _ _ _ state owner Owner.
 have Head:=captured_head _ _ _ _ state Reset c rest Cells.
 have Member:List.In c(cells _ _ _ _ state) by rewrite Cells;left.
 have OwnerCell:J.cell_owner c=Some owner by rewrite/J.cell_owner Stage.
 have Raw:=Compatible c Member owner OwnerCell Observed.
 case:Head=>[Good|[cause[InCause Bad]]].
 - by rewrite PC Good.
 - exfalso. exact(Bad(Raw cause InCause)).
Qed.
Print Assumptions observed_writeback_pc.
End IMPCJointHeadInterface.
