From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryHeadReferenceWidth MemoryQueueReferenceCountStep MemoryQueueReferenceDequeue.
Module MemoryWidthLabelledOldHead.
Theorem same_owner_old_head_width q choices inputs initial k older i0 previous i1 states tokens stores entry labels cache query output captured tail
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 previous)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous i1 states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]previous i1 false=Some states ->
 labels=Some captured::tail ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured ->
 is_zero(Store.acc(EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.reference_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc(MemoryQueueCheckerHead.MemoryQueueCheckerHead.checker_wire(MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q))(ActualRegisterLane.ActualRegisterLane.lane_store after)=
 Store.acc(EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.reference_width q)(ActualRegisterLane.ActualRegisterLane.lane_store after).
Proof.
 move=> Initialize Along History Evaluate Head SameOwner Valid.
 have Queue:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_queue_history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous tokens stores entry labels cache query output History.
 have Nonempty:labels<>[::]. { rewrite Head. discriminate. }
 have Ready:MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after)=true.
 { destruct q;unfold MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid;cbn[EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.reference_valid]in Valid;by rewrite Valid. }
 have Dequeued:=MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.labelled_reference_dequeues q choices k(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 previous i1 states tokens stores entry labels before after Queue Nonempty Ready.
 have[e[d[f[iv[Ve[Vd[Vf[Vi[Enqueue Dequeue]]]]]]]]]:=MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.actual_controls q before after.
 have NotEmpty:MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f=false.
 { rewrite Dequeued Ready in Dequeue.
   change(true= ~~MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f)in Dequeue.
   case Empty:(MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f)in Dequeue;first discriminate.
   exact Empty. }
 have[actual[rest[Shape[Legal[Width Equal]]]]]:=EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.same_trace_head_width_transport q choices inputs initial k older i0 previous i1 states tokens stores entry labels cache query output e d f before after Initialize Along History Evaluate Ve Vd Vf NotEmpty.
 rewrite Head in Shape. injection Shape as SameCaptured SameTail. subst actual.
 exact(Equal SameOwner Valid).
Qed.
Print Assumptions same_owner_old_head_width.
End MemoryWidthLabelledOldHead.
