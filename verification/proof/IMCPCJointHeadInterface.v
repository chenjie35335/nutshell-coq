From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCCaptureControlFacts IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
Module IMCPCJointHeadInterface.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Record view choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Type:={
 expected:bits;
 last_retired:option IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt;
 actual_effect_replay:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.replay choices initial whole current expected last_retired;
 expected_reference:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices current expected;
 cells:seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell;
 writeback_source:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_binding choices current cells;
 captured_head:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 forall c rest,cells=c::rest ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39 expected \/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.bad_cause c
}.
Theorem observed_writeback_pc choices initial whole current(state:view choices initial whole current)owner:
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial whole current owner ->
 (forall c,List.In c(cells _ _ _ _ state) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.observed_raw_compatibility choices initial whole current c) ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=low 39(expected _ _ _ _ state).
Proof.
 move=>Reset Owner Observed Compatible.
 have[c[rest[Cells[Stage PC]]]]:=writeback_source _ _ _ _ state owner Owner.
 have Head:=captured_head _ _ _ _ state Reset c rest Cells.
 have Member:List.In c(cells _ _ _ _ state) by rewrite Cells;left.
 have OwnerCell:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner by rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner Stage.
 have Raw:=Compatible c Member owner OwnerCell Observed.
 case:Head=>[Good|[cause[InCause Bad]]].
 - by rewrite PC Good.
 - exfalso. exact(Bad(Raw cause InCause)).
Qed.
Print Assumptions observed_writeback_pc.
End IMCPCJointHeadInterface.
