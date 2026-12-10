From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXMemoryReportExecutionAncestor EXMemoryRequestPipelineTrace EXMemoryRequestPipelineOwner EXForwardFlushEquality EXMemoryPendingFlowExecution.
Module EXMemoryReportExecutionAncestorConsumption.
Theorem checker_same_execution_consumption q choices initial whole k states tokens stores entry labels cache query output older edge_inputs
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)owner:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older edge_inputs states current tokens stores entry labels cache query output ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists n older inputs past ptokens pstores pentry plabels pcache pquery poutput,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n)older inputs past,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole n older inputs past view ptokens pstores pentry plabels pcache pquery poutput /\
 k=n.+2 /\ EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token ptokens=Some owner /\
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 stores owner=pstores owner /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole 2
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view ptokens pstores pentry plabels pcache pquery poutput)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of current tokens stores entry labels cache query output).
Proof.
 move=> History Slot.
 destruct History as
 [initial_inputs inputs states view Initialize Prefix FirstHistory
 |k1 older1 i1 s1 i2 s2 tokens1 stores1 entry1 labels1 cache1 query1 output1 v1 v2 H1 Prefix2 NextHistory2].
 - discriminate Slot.
 - unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in Slot.
   cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]in Slot.
   case Reset2:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)))in Slot;last discriminate Slot.
   destruct H1 as
   [initial_inputs inputs states view Initialize Prefix FirstHistory
   |n older0 i0 s0 j1 t1 tokens0 stores0 entry0 labels0 cache0 query0 output0 v0 u1 E0 Prefix1 NextHistory1].
   + discriminate Slot.
   + unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in Slot.
     cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in Slot.
     case Reset0:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in Slot;last discriminate Slot.
     case Flush0:(is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in Slot;last discriminate Slot.
     case Consume0:(is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in Slot;first discriminate Slot.
     cbn in Slot.
     have H0:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E0.
     have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ H0.
     have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
     have[last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices n s0 tokens0(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices n s0 tokens0 stores0 Origin).
     have Bound:owner<n.
     { destruct Order as[_[EX Rest]]. unfold EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in EX. rewrite Slot in EX. apply/ltP. exact EX. }
     exists n,older0,i0,s0,tokens0,stores0,entry0,labels0,cache0,query0,output0,v0.
     split;first exact E0. split;first reflexivity. split;first exact Slot.
     split;first exact Consume0. split;first exact Reset0. split.
     * rewrite EXForwardFlushEquality.EXForwardFlushEquality.ex_wb_flush_equal. exact Flush0.
     * split.
       -- rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older n.+1 _ _ owner(ltn_trans Bound(ltnSn n))).
          exact(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older n _ _ owner Bound).
       -- have Link0:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link_next q choices initial whole n older0 i0 s0 j1 t1 tokens0 stores0 entry0 labels0 cache0 query0 output0 v0 u1 E0 Prefix1 NextHistory1.
          have Middle:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_next q choices initial whole n older0 i0 s0 j1 t1 tokens0 stores0 entry0 labels0 cache0 query0 output0 v0 u1 E0 Prefix1 NextHistory1.
          have Link1:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link_next q choices initial whole n.+1 s0 j1 t1 i2 s2 _ _ _ _ _ _ _ u1 v2 Middle Prefix2 NextHistory2.
          eapply EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier;first exact Link0.
          eapply EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier;first exact Link1.
          apply EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here.
Qed.
Print Assumptions checker_same_execution_consumption.
End EXMemoryReportExecutionAncestorConsumption.
