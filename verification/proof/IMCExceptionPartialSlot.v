From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestorFacts IMStartupResetExecutionDomain IMStrictLinkedCheckerWindow.
From NutProof Require IMCExceptionEventDelay.
Module IMCExceptionPartialSlot.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Import ActualRegisterLane.ActualRegisterLane.
Definition store {choices}(point:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Lemma reached q choices initial whole point:EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial whole point ->DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices point)(store point).
Proof.
 move=>Execution.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices point)Execution.
 exact(EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached q choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices point)History(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point))(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point))).
Qed.

Theorem after_reset q choices initial whole response slot :
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole ->
 link q choices initial whole response slot -> is_zero (Store.acc 1297%num (store slot))=true.
Proof.
 move=> Startup Link.
 have Run:=link_right_execution q choices initial whole response slot Link.
 have At:=reached q choices initial whole slot Run.
 have Cycle:=link_cycle q choices initial whole response slot Link.
 have Reset:=Startup (cycle choices slot) _ At.
 by rewrite /store (FetchResetAliases.FetchResetAliases.core_source (actual choices slot)) Reset Cycle.
Qed.

Theorem before_wb choices initial whole slot writeback (current : point choices) :
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole slot writeback ->
 store writeback=store current ->
 is_zero (Store.acc 1297%num (store slot))=true ->
 ~~is_zero (Store.acc 41924%num (store current))=false ->
 is_zero (Store.acc 42680%num (store slot))=true.
Proof.
 move=> Link Same Core Quiet.
 have [wb [Carry _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view
   choices initial whole slot writeback Link.
 rewrite -Same /store -Carry in Quiet.
 exact(proj1(IMCExceptionEventDelay.IMCExceptionEventDelay.wb_normal (actual choices slot) wb Core Quiet)).
Qed.
Print Assumptions after_reset.
Print Assumptions before_wb.
End IMCExceptionPartialSlot.
