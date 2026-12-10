From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportQueueOrderedStoreAddress MemoryQueueReferenceCountStep MemoryQueueReferenceDequeue.
Module MemoryStoreAddressLabelledOldHead.
Theorem old_head_address choices k older i0 previous i1 states tokens stores entry labels captured tail
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 previous)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous i1 states):
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k previous tokens stores entry labels ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]previous i1 false=Some states ->
 labels=Some captured::tail ->
 is_zero(Store.acc(8774%num)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 9128%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=EXMemoryReportQueueStoreAddress.EXMemoryReportQueueStoreAddress.captured_address_value captured.
Proof.
 move=> Queue Evaluate Head Valid.
 have Nonempty:labels<>[::]. { rewrite Head. discriminate. }
 have Ready:MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(ActualRegisterLane.ActualRegisterLane.lane_store after)=true.
 { change(~~is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true). by rewrite Valid. }
 have Dequeued:=MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.labelled_reference_dequeues MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 previous i1 states tokens stores entry labels before after Queue Nonempty Ready.
 have[e[d[f[iv[Ve[Vd[Vf[Vi[Enqueue Dequeue]]]]]]]]]:=MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.actual_controls MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue before after.
 have NotEmpty:MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f=false.
 { rewrite Dequeued Ready in Dequeue.
   change(true= ~~MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f)in Dequeue.
   case Empty:(MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f)in Dequeue;first discriminate.
   exact Empty. }
 have[actual[rest[Shape Equal]]]:=EXMemoryReportQueueOrderedStoreAddress.EXMemoryReportQueueOrderedStoreAddress.nonempty_ordered_same_history_head choices k(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 previous i1 states tokens stores entry labels e d f before after Queue Evaluate Ve Vd Vf NotEmpty.
 rewrite Head in Shape. injection Shape as SameCaptured SameTail. subst actual. exact Equal.
Qed.
Print Assumptions old_head_address.
End MemoryStoreAddressLabelledOldHead.
