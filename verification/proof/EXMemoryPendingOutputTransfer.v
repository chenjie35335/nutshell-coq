From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require EXMemoryRequestPipelineTrace EXMemoryPendingBusyPipelineStep DUTMemoryOutputQueryClear.
Module EXMemoryPendingOutputTransfer.
Theorem busy_transfer_empties_query q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query=None.
Proof.
 move=> History Busy Transfer.
 have Clear:=DUTMemoryOutputQueryClear.DUTMemoryOutputQueryClear.output_capture_clears_query view Transfer.
 have[Request[Capture Rest]]:=EXMemoryPendingBusyPipelineStep.EXMemoryPendingBusyPipelineStep.busy_preserves_pending_query view k tokens entry query Busy.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root[Width Fields]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have Next:=DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_state view Width.
 unfold DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3565,
 DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3727,
 DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3728 in Next.
 rewrite Capture Clear in Next.
 have Empty:Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
 { case Reset:(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;
   case Flush:(is_zero(Store.acc 76%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;exact Next. }
 split;first exact Empty.
 unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query.
 rewrite Empty. reflexivity.
Qed.
Print Assumptions busy_transfer_empties_query.
End EXMemoryPendingOutputTransfer.
