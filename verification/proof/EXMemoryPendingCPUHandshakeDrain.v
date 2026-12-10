From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require EXMemoryRequestPipelineTrace EXMemoryPendingBusyPipelineStep DUTMemoryOutputReadyClear.
Module EXMemoryPendingCPUHandshakeDrain.
Theorem busy_cpu_handshake_drains_pipeline q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 query=None ->
 is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 92%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 exists c,output=Some c /\
 Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc 3554%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query=None /\
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output=None.
Proof.
 move=> History Busy QueryEmpty CPU Ready.
 have[Request[Capture Rest]]:=EXMemoryPendingBusyPipelineStep.EXMemoryPendingBusyPipelineStep.busy_preserves_pending_query view k tokens entry query Busy.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root[QueryWidth[OutputWidth[QueryCredit OutputCredit]]]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have QueryZero:is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in QueryCredit.
   rewrite QueryEmpty in QueryCredit.
   case Flag:(is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in QueryCredit;first exact Flag.
   destruct QueryCredit as[c Impossible]. discriminate Impossible. }
 have QueryWord:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.zero_one _ QueryWidth QueryZero.
 have Buffer:Store.acc 3554%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { have[bit Word]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ OutputWidth.
   destruct bit;first exact Word.
   have Source:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.output_source view.
   case Bypass:(is_zero(Store.acc 3707%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Source.
   - rewrite Word in Source. rewrite Source in CPU. discriminate CPU.
   - have Fitted:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.fit_one_zero _ Request.
     rewrite Fitted in Source. rewrite Source in CPU. discriminate CPU. }
 have OutputCaptureZero:is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Flag:(is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have Need:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.output_capture_needs_query view Flag.
   rewrite QueryZero in Need. discriminate Need. }
 have Clear:=DUTMemoryOutputReadyClear.DUTMemoryOutputReadyClear.ready_clears_output view Ready Buffer.
 have QueryNext:=DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_state view QueryWidth.
 unfold DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3565,
 DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3727,
 DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3728,
 DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3566 in QueryNext.
 rewrite Capture QueryWord in QueryNext.
 have QueryDone:Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
 { case Reset:(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in QueryNext;
   case Flush:(is_zero(Store.acc 76%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in QueryNext;
   case WasClear:(is_zero(Store.acc 3731%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in QueryNext;exact QueryNext. }
 have OutputNext:=DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.output_next_state view OutputWidth.
 unfold DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3553,
 DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3722,
 DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3723 in OutputNext.
 rewrite OutputCaptureZero Clear in OutputNext.
 have OutputDone:Store.acc 3554%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
 { case Reset:(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in OutputNext;
   case Flush:(is_zero(Store.acc 76%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in OutputNext;exact OutputNext. }
 unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in OutputCredit.
 rewrite Buffer in OutputCredit. cbn[is_zero]in OutputCredit.
 destruct OutputCredit as[c At]. exists c. split;first exact At. split;first exact QueryDone. split;first exact OutputDone. split.
 - unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query. rewrite QueryDone. reflexivity.
 - unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output. rewrite OutputDone. reflexivity.
Qed.
Print Assumptions busy_cpu_handshake_drains_pipeline.
End EXMemoryPendingCPUHandshakeDrain.
