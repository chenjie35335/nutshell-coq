From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require EXMemoryReportQueueHistory EXMemoryReportJointWitness.
Module EXMemoryReportQueueWitness.
Definition known choices k stores entry :Prop :=
 exists e,entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e<k /\ EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores e.
Lemma witnessed_advance choices k store stores e :
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e<k ->EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores e ->EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices(EXFunctionHistory.EXFunctionHistory.record_issue k store stores)e.
Proof.
 move=> Age [older [inputs [states [tokens [origin [view [History [Source [Token [Maps Gate]]]]]]]]]].
 exists older,inputs,states,tokens,origin,view.
 split;first exact History. split;first exact Source. split;first exact Token.
 split;last exact Gate. move=> id Bound.
 rewrite (EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k store stores id(ltn_trans Bound Age)). exact(Maps id Bound).
Qed.
Lemma advance_forall (P:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture->Prop) ev entry labels :
 List.Forall P labels ->(MemoryQueueHistory.MemoryQueueHistory.enqueue ev=true ->P entry) ->List.Forall P(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels ev entry labels).
Proof.
 move=> Old New. unfold EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels.
 case Normal:(MemoryQueueHistory.MemoryQueueHistory.normal ev);last constructor.
 apply List.Forall_app. split.
 - case Dequeue:(MemoryQueueHistory.MemoryQueueHistory.dequeue ev);last exact Old.
   destruct labels;first constructor. inversion Old;assumption.
 - case Enqueue:(MemoryQueueHistory.MemoryQueueHistory.enqueue ev);last constructor.
   constructor;[exact(New Enqueue)|constructor].
Qed.
Theorem same_current_origin_witnesses q choices k states tokens stores entry labels :
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k states tokens stores entry labels ->List.Forall(known choices k stores)labels.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels v0 v1 History IH Evaluate].
 - constructor.
 - have Old:List.Forall(known choices k.+1(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores))labels.
   { eapply List.Forall_impl;last exact IH.
     move=> label [e [At [Age Witness]]].
     exists e. split;first exact At. split;first exact(ltn_trans Age(ltnSn k)).
     exact(witnessed_advance choices k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores e Age Witness). }
   apply advance_forall;first exact Old.
   move=> Enqueue.
   have Joint:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.history_next choices k older i0 s0 i1 s1 tokens stores entry v0 v1
    (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint q choices k s0 tokens stores entry labels History)Evaluate.
   have Active:is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store v1))=false.
   { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero. exact Enqueue. }
   have [e [At Width]]:=EXMemoryReportAcceptedOrigin.EXMemoryReportAcceptedOrigin.accepted_labelled_payload
    q choices k.+1(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1
    (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)
    (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)v0 v1 Joint Active.
   exists e. split;first exact At. split.
   + exact(EXMemoryReportJointWitness.EXMemoryReportJointWitness.capture_earlier _ _ _ _ _ _ Joint e At).
   + exact(EXMemoryReportJointWitness.EXMemoryReportJointWitness.same_history_capture_witness _ _ _ _ _ _ Joint e At).
Qed.
Theorem actual_capture_member q choices k states tokens stores entry labels e :
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k states tokens stores entry labels ->List.In(Some e)labels ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e<k /\ EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores e.
Proof.
 move=> History Member.
 have All:=same_current_origin_witnesses q choices k states tokens stores entry labels History.
 have Pointwise:=proj1(List.Forall_forall (known choices k stores) labels)All.
 have [actual [Same Facts]]:=Pointwise(Some e)Member.
 inversion Same;subst actual. exact Facts.
Qed.
Print Assumptions same_current_origin_witnesses.
Print Assumptions actual_capture_member.
End EXMemoryReportQueueWitness.
