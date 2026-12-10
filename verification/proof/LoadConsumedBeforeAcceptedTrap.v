From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLSUReverseCompletionSelect DUTLSUReverseCompletionInner DUTLSUReversePartialEntry DUTLSUInnerStateTransition DUTLSUInnerStateCases DUTLSUInnerStateFrame EXForwardFlushEquality DUTLSUInputBindings EffectiveWriteIntent.
From NutProof Require EXMemoryReportExecutionAncestorFacts EXMemoryAcceptedFlowPhase EXMemoryReachedLSUControls DUTLSUInputLive DUTLSUInnerStateWidthRun.
Module LoadConsumedBeforeAcceptedTrap.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module L:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module B:=DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module MQ:=MemoryQueueHistory.MemoryQueueHistory.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).

Lemma wb_flush_clear_ex_word {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 8320%num(A.lane_store view))=true ->Store.acc 7951%num(A.lane_store view)=[::false].
Proof.
 move=>Clear.
 have Typ:=DUTLSUInputBindings.DUTLSUInputBindings.wire_type choices phase previous inputs states view 7951%num 1
  ltac:(cbn[DUTLSUInputBindings.DUTLSUInputBindings.wires List.In];tauto).
 have Alias:=A.lane_reference_connection view 7951%num 7950%num 1
  ltac:(apply EXForwardFlushEquality.EXForwardFlushEquality.pending;unfold EXForwardFlushEquality.EXForwardFlushEquality.statements;right;left;reflexivity)Typ.
 have Width:size(Store.acc 7951%num(A.lane_store view))= 1 by rewrite Alias L.fit_uint_low size_low.
 have[bit Word]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 have Zero:is_zero(Store.acc 7951%num(A.lane_store view))=true.
 { rewrite(EXForwardFlushEquality.EXForwardFlushEquality.ex_wb_flush_equal view). exact Clear. }
 destruct bit;last exact Word. rewrite Word in Zero. discriminate Zero.
Qed.

(* Actual trap is a conclusion of the phase contradiction. No normal-state,
   full-data, noTrap or noPartial premise is imposed on either real edge. *)
Theorem consumed_before_pending_requires_trap choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)b0 b1 b2 b3 b4 b6:
 size(Store.acc 45243%num(A.lane_store before))= 2 ->
 Store.acc 44938%num(A.lane_store before)=[::false;false;false] ->
 Store.acc 41569%num(A.lane_store before)=[::b0;b1;b2;b3;b4;false;b6] ->
 is_zero(Store.acc 41573%num(A.lane_store before))=false ->
 Store.acc 7967%num(A.lane_store before)=from_nat 3 1 ->
 is_zero(Store.acc 8256%num(A.lane_store before))=false ->
 Store.acc 45243%num(A.lane_store after)=from_nat 2 2 ->
 is_zero(Store.acc 42680%num(A.lane_store before))=false.
Proof.
 move=>Width Idle Function Input FU Consume Pending.
 case NoTrap:(is_zero(Store.acc 42680%num(A.lane_store before)));last reflexivity.
 exfalso.
 have Complete:=DUTLSUReverseCompletionSelect.DUTLSUReverseCompletionSelect.selected_lsu_complete before FU Consume.
 have Active:is_zero(Store.acc 41741%num(A.lane_store before))=false by rewrite Complete.
 have Phases:=DUTLSUReverseCompletionInner.DUTLSUReverseCompletionInner.selected_completion_phase
  before b0 b1 b2 b3 b4 b6 Width Idle Function Input NoTrap Active.
 have Carry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices p0 p1 older i0 s0 i1 s1 before after B.InnerState.
 change(Store.acc 45243%num(A.lane_store after)=Store.acc 45243%num(C.next_registers(V.view_state before)))in Carry.
 destruct Phases as[[State Response]|Cached].
 - have Next:=DUTLSUReversePartialEntry.DUTLSUReversePartialEntry.state2_response_next before State Response.
   destruct Next as[IdleNext|PartialNext];rewrite -Carry Pending in IdleNext || rewrite -Carry Pending in PartialNext;discriminate.
 - have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state before Width.
   rewrite(DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_3 before Cached)in Next.
   case:(is_zero(Store.acc 44960%num(A.lane_store before)))in Next;rewrite -Carry Pending in Next;discriminate Next.
Qed.

Theorem actual_link_consume_accepted_requires_trap choices inputs initial before response owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response ->
 MQ.enqueue(MQ.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true ->
 T.ex_token(P.tokens choices before)=Some owner ->Store.acc 7967%num(store before)=from_nat 3 1 ->
 is_zero(Store.acc 8320%num(store before))=true ->is_zero(Store.acc 8256%num(store before))=false ->
 is_zero(Store.acc 42680%num(store before))=false.
Proof.
 move=>Initialize Along Link Enqueue Slot FU Flush Consume.
 have AfterExecution:=PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Link.
 destruct Link as[k older i0 s0 i1 s1 tok origin entry labels cache query output v0 v1 Execution Prefix History].
 cbn[P.point_of P.tokens P.actual store]in Enqueue,Slot,FU,Flush,Consume|-*.
 have BeforeHistory:=EF.projects_trace Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  k older i0 s0 v0 tok origin entry labels cache query output Execution.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ BeforeHistory.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k s0 tok
  (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tok origin Origin)(V.view_state v0)(V.view_root v0).
 have Clear:=wb_flush_clear_ex_word v0 Flush.
 have InputWord:=DUTLSUInputLive.DUTLSUInputLive.same_slot_is_lsu_input choices(F.Cycle k)older i0 s0 v0 tok owner Valid Slot FU Clear.
 have Input:is_zero(Store.acc 41573%num(A.lane_store v0))=false by rewrite InputWord.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _
  BeforeHistory(V.view_state v0)(V.view_root v0).
 have[Idle[b0[b1[b2[b3[b4[b6 Function]]]]]]]:=EXMemoryReachedLSUControls.EXMemoryReachedLSUControls.reached_active_controls
  choices inputs initial k(A.lane_store v0)Initialize Along Reached Input.
 have BeforePrefix:EF.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)s0.
 { destruct Execution;assumption. }
 destruct BeforePrefix as[sample[samples[future[Whole Run]]]].
 have Width:=DUTLSUInnerStateWidthRun.DUTLSUInnerStateWidthRun.actual_run_width choices
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))initial 0 sample samples s0
  (F.Cycle k)older i0 v0 Initialize Run.
 have[Flow Window]:=EF.execution_preserves_flow Q.LoadQueue choices inputs initial k.+1 s0 i1 s1 v1 _ _ _ _ _ _ _ Initialize Along AfterExecution.
 have Accepted:is_zero(Store.acc 9358%num(A.lane_store v1))=false.
 { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero.
   change(lsb(Store.acc 9358%num(A.lane_store v1))=true)in Enqueue. exact Enqueue. }
 have[Backend[CPU[Pending Rest]]]:=EXMemoryAcceptedFlowPhase.EXMemoryAcceptedFlowPhase.accepted_flow_phase
  Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k.+1 s1 _ _ _ _ _ _ _
  (F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 v0 v1 History Flow Accepted.
 exact(consumed_before_pending_requires_trap choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1
  b0 b1 b2 b3 b4 b6 Width Idle Function Input FU Consume Pending).
Qed.
Print Assumptions actual_link_consume_accepted_requires_trap.
End LoadConsumedBeforeAcceptedTrap.
