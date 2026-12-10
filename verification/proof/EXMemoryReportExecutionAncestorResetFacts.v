From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXMemoryReportExecutionAncestor MemorySurvivingCheckerReset MemoryQueueResetReference.
Module EXMemoryReportExecutionAncestorResetFacts.
Lemma checker_next_has_previous_wb q choices initial whole p next id :
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next)=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices p)=Some id.
Proof.
 move=> Link. destruct Link. cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens].
 case Reset:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)));last discriminate.
 exact(fun Slot=>Slot).
Qed.
Lemma wb_next_implies_previous_normal q choices initial whole p next id :
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next)=Some id ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)))=true.
Proof.
 move=> Link. destruct Link. cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens].
 rewrite(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset v0 q).
 case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)));last discriminate.
 move=> Slot. reflexivity.
Qed.
Lemma checker_next_implies_previous_normal q choices initial whole p next id :
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next)=Some id ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)))=true.
Proof.
 move=> Link. destruct Link. cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of].
 exact(MemorySurvivingCheckerReset.MemorySurvivingCheckerReset.checker_survives_step v0 q k tok id).
Qed.
Print Assumptions checker_next_has_previous_wb.
Print Assumptions wb_next_implies_previous_normal.
Print Assumptions checker_next_implies_previous_normal.
End EXMemoryReportExecutionAncestorResetFacts.
