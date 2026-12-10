From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowExecution DUTMemoryRequestPipelineSuccessfulNoFault DUTMemoryRequestPipelineControl DUTLSUPFRoute.
From NutProof Require DUTMemoryBusyQuerySnapshotHold DUTLSUSATPRoute DUTMemoryQueryHitVector DUTMemoryQueryADBindings DUTMemoryQueryADCongruence DUTMemoryQuerySelector DUTMemoryQueryCommandStep.
Module EXMemorySurvivingQueryADHold.
Theorem surviving_query_ad_holds q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output c d after_inputs after_states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states after_inputs after_states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 query=Some c ->
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query=Some d ->
 Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 5382%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 5382%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Initialize Along E Query Recorded Hit.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root[QWidth[OWidth[QCredit OCredit]]]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 change(size(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1)in QWidth.
 have CurrentActive:is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { change(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))query)in QCredit.
   unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in QCredit.
   case Bit:(is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in QCredit;last exact Bit.
   rewrite Query in QCredit. discriminate QCredit. }
 have NextActive:is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false.
 { unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query in Recorded.
   case Bit:(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))in Recorded;last exact Bit. discriminate Recorded. }
 have Carry:=DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous edge_inputs states after_inputs after_states view after DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Query.
 cbn[DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg]in Carry.
 have AfterActive:is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false by rewrite Carry.
 have AfterWidth:size(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store after))= 1.
 { rewrite Carry. exact(DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_width_one view). }
 have CurrentWord:Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { have[b Word]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ QWidth.
   destruct b;first exact Word. rewrite Word in CurrentActive. discriminate CurrentActive. }
 have AfterWord:Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true].
 { have[b Word]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ AfterWidth.
   destruct b;first exact Word. rewrite Word in AfterActive. discriminate AfterActive. }
 have SameQuery:Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)by rewrite CurrentWord AfterWord.
 have Busy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { have Stage:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_stage _ _ _ _ _ _ Flow)c Query.
   destruct Stage as[Mode|Mode];rewrite Mode;reflexivity. }
 have FU:=EXMemoryPendingQueryLsuSource.EXMemoryPendingQueryLsuSource.surviving_query_has_lsu_source q choices inputs initial k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view d Initialize Along History Flow Recorded.
 have[p0[p1[older[i0[s0[i1[before[prev PrevFU]]]]]]]]:=Window c Query.
 have Satp:=DUTLSUSATPRoute.DUTLSUSATPRoute.live_query_lsu_satp_holds choices p1(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 previous edge_inputs states after_inputs after_states prev view after FU AfterActive.
 have SameHit:=DUTMemoryBusyQuerySnapshotHold.DUTMemoryBusyQuerySnapshotHold.busy_same_query_satp_hit_holds choices p1(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 previous edge_inputs states after_inputs after_states prev view after Busy SameQuery Satp.
 have Snapshot:=DUTMemoryBusyQuerySnapshotHold.DUTMemoryBusyQuerySnapshotHold.busy_preserves_snapshots choices p1(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 previous edge_inputs states after_inputs after_states prev view after Busy.
 have QueryAlias:Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 after)(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 view)SameQuery. }
 have AliasHold l:Store.acc(DUTMemoryRequestPipelineSnapshotAliasBindings.DUTMemoryRequestPipelineSnapshotAliasBindings.port l)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(DUTMemoryRequestPipelineSnapshotAliasBindings.DUTMemoryRequestPipelineSnapshotAliasBindings.port l)(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite(DUTMemoryRequestPipelineSnapshotAliasBindings.DUTMemoryRequestPipelineSnapshotAliasBindings.actual_alias after l)(DUTMemoryRequestPipelineSnapshotAliasBindings.DUTMemoryRequestPipelineSnapshotAliasBindings.actual_alias view l)(Snapshot l). }
 have Vector:=DUTMemoryQueryHitVector.DUTMemoryQueryHitVector.hit_vector_same_fields after view QueryAlias Satp(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Address)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry3)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry2)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry1)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry0).
 have AfterHit:Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] by rewrite SameHit.
 have Selector:=DUTMemoryQuerySelector.DUTMemoryQuerySelector.hit_same_selector after view Vector AfterHit Hit.
 have Command:=DUTMemoryQueryCommandStep.DUTMemoryQueryCommandStep.busy_port_holds choices p1(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 previous edge_inputs states after_inputs after_states prev view after Busy.
 have Wire n w:List.In(n,Fuint w)DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.wires -> Store.acc n(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc n(ActualRegisterLane.ActualRegisterLane.lane_store view) -> DUTMemoryQueryADCongruence.DUTMemoryQueryADCongruence.same_field after view n.
 { move=>Member Value. split;last exact Value.
   by rewrite(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.wire_type _ _ _ _ _ after n w Member)(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.wire_type _ _ _ _ _ view n w Member). }
 have H3611:=Wire 3611%num 121 ltac:(cbn[DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.wires List.In];tauto)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry3).
 have H3612:=Wire 3612%num 121 ltac:(cbn[DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.wires List.In];tauto)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry2).
 have H3613:=Wire 3613%num 121 ltac:(cbn[DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.wires List.In];tauto)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry1).
 have H3614:=Wire 3614%num 121 ltac:(cbn[DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.wires List.In];tauto)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry0).
 have H3619:=Wire 3619%num 4 ltac:(cbn[DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.wires List.In];tauto)Command.
 exact(proj2(DUTMemoryQueryADCongruence.DUTMemoryQueryADCongruence.selected_metadata_ad after view Selector H3611 H3612 H3613 H3614 H3619)).
Qed.
Print Assumptions surviving_query_ad_holds.
End EXMemorySurvivingQueryADHold.
