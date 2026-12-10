From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryReportDataOwnerHistory EXMemoryReportJointKinds MemoryQueueAcceptedRetainedData EXMemoryReportQueueHistory MemoryQueueHistory MemoryQueueInitial MemoryQueueFirstNoEnqueue.
Module EXMemoryReportQueueData.
Definition label_data(entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture):bits:=match entry with None=>[::]|Some e=>DUTMemoryReportDataOwnerStep.DUTMemoryReportDataOwnerStep.captured_data e end.
Definition datas(words:seq(seq bits)):=map(nth [::]^~1)words.
Lemma advance_datas ev entry words labels :
 datas words=map label_data labels ->
 (MemoryQueueHistory.MemoryQueueHistory.enqueue ev=true ->(nth [::]^~1)(MemoryQueueHistory.MemoryQueueHistory.payload ev)=label_data entry) ->
 datas(MemoryQueueHistory.MemoryQueueHistory.advance ev words)=map label_data(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels ev entry labels).
Proof.
 move=> Old New. unfold datas,MemoryQueueHistory.MemoryQueueHistory.advance,EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels.
 case Normal:(MemoryQueueHistory.MemoryQueueHistory.normal ev);last reflexivity.
 rewrite !map_cat.
 have Tail:map((nth [::]^~1))(if MemoryQueueHistory.MemoryQueueHistory.dequeue ev then behead words else words)=
 map label_data(if MemoryQueueHistory.MemoryQueueHistory.dequeue ev then behead labels else labels).
 { case Dequeue:(MemoryQueueHistory.MemoryQueueHistory.dequeue ev);last exact Old.
   by rewrite !EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.map_drop -Old. }
 rewrite Tail. case Enqueue:(MemoryQueueHistory.MemoryQueueHistory.enqueue ev);last reflexivity.
 cbn. by rewrite (New Enqueue).
Qed.
Theorem accepted_labelled_data choices k p0 p1 older i0 s0 i1 s1 tokens stores entry
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k s1 tokens stores entry ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists e,entry=Some e /\ MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreData(ActualRegisterLane.ActualRegisterLane.lane_store after)=label_data(Some e).
Proof.
 move=> H Fire.
 have[e[At Width]]:=EXMemoryReportJointFlags.EXMemoryReportJointFlags.accepted_has_joint_capture MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k p0 p1 older i0 s0 i1 s1 tokens stores entry before after H Fire.
 have Kind:=EXMemoryReportJointKinds.EXMemoryReportJointKinds.accepted_capture_kind MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k p0 p1 older i0 s0 i1 s1 tokens stores entry before after H Fire e At.
 exists e. split;first exact At.
 rewrite(MemoryQueueAcceptedRetainedData.MemoryQueueAcceptedRetainedData.accepted_retained_payload choices p0 p1 older i0 s0 i1 s1 before after Fire).
 rewrite(DUTMemoryReportDataOwnerHistory.DUTMemoryReportDataOwnerHistory.current_write_data choices k s1 tokens stores entry p1 s0 i1 after e H At Kind).
 unfold label_data,DUTMemoryReportDataOwnerStep.DUTMemoryReportDataOwnerStep.captured_data.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Print Assumptions accepted_labelled_data.
Theorem actual_labelled_datas choices k states tokens stores entry labels :
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k states tokens stores entry labels ->
 exists state,LoCircuit.LoCircuit.state_at [::] states=Some state /\
 datas(MemoryQueueHistory.MemoryQueueHistory.next_contents MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue state)=map label_data labels /\ List.Forall EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.present labels.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels v0 v1 History IH Evaluate].
 - exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   have [old [Root Zero]]:=MemoryQueueInitial.MemoryQueueInitial.initial_controls choices initial_inputs initial Initialize.
   have First:=MemoryQueueInitial.MemoryQueueInitial.first_state_step MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states view old Root Zero Evaluate.
   have Fire:=MemoryQueueFirstNoEnqueue.MemoryQueueFirstNoEnqueue.first_enqueue_false MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view Initialize.
   have NoEnqueue:MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=false.
   { change(lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false). by rewrite Fire. }
   rewrite First. unfold MemoryQueueHistory.MemoryQueueHistory.advance. rewrite NoEnqueue.
   case Normal:(MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)));last by split;[reflexivity|constructor].
   case Dequeue:(MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)));split;try reflexivity;constructor.
 - destruct IH as [state [Root [Widths Present]]].
   have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Actual. inversion Actual;subst state.
   have Joint:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.history_next choices k older i0 s0 i1 s1 tokens stores entry v0 v1
    (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k s0 tokens stores entry labels History)Evaluate.
   have Accepted:MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=true ->
    exists e,EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry=Some e /\
    (nth [::]^~1)(MemoryQueueHistory.MemoryQueueHistory.payload(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)))=label_data(Some e).
   { move=> Enqueue.
     have Active:is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(ActualRegisterLane.ActualRegisterLane.lane_store v1))=false.
     { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero. exact Enqueue. }
     have [e [At Width]]:=accepted_labelled_data
      choices k.+1(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1
      (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)
      (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)v0 v1 Joint Active.
     exists e. split;first exact At.
     change((nth [::]^~1)(MemoryQueueContentsEdge.MemoryQueueContentsEdge.incoming MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(ActualRegisterLane.ActualRegisterLane.lane_store v1))=label_data(Some e)).
     exact Width. }
   exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   split.
   + rewrite (MemoryQueueHistory.MemoryQueueHistory.successful_state_step MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Evaluate).
     apply advance_datas;first exact Widths.
     move=> Enqueue. have [e [At Width]]:=Accepted Enqueue. by rewrite At.
   + apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_present;first exact Present.
     move=> Enqueue. have [e [At Width]]:=Accepted Enqueue. by exists e.
Qed.
Print Assumptions actual_labelled_datas.
End EXMemoryReportQueueData.
