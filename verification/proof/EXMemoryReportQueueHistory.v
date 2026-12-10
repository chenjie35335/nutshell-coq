From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportAcceptedOrigin MemoryQueueHistory MemoryQueueInitial MemoryQueueFirstNoEnqueue.
Module EXMemoryReportQueueHistory.
Definition label_width(entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture):bits :=
 match entry with None=>[::] |Some e=>DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e) end.
Definition advance_labels(ev:MemoryQueueHistory.MemoryQueueHistory.event)(entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture) labels :=
 if MemoryQueueHistory.MemoryQueueHistory.normal ev then (if MemoryQueueHistory.MemoryQueueHistory.dequeue ev then behead labels else labels)++
 (if MemoryQueueHistory.MemoryQueueHistory.enqueue ev then [::entry] else [::]) else [::].
Definition widths(words:seq(seq bits)) := map (head [::]) words.
Definition present(entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture):Prop :=exists e,entry=Some e.
Lemma map_drop {A B:Type}(f:A->B) xs : map f(behead xs)=behead(map f xs).
Proof. by case: xs. Qed.
Lemma advance_widths ev entry words labels :
 widths words=map label_width labels ->
 (MemoryQueueHistory.MemoryQueueHistory.enqueue ev=true ->head [::](MemoryQueueHistory.MemoryQueueHistory.payload ev)=label_width entry) ->
 widths(MemoryQueueHistory.MemoryQueueHistory.advance ev words)=map label_width(advance_labels ev entry labels).
Proof.
 move=> Old New. unfold widths,MemoryQueueHistory.MemoryQueueHistory.advance,advance_labels.
 case Normal:(MemoryQueueHistory.MemoryQueueHistory.normal ev);last reflexivity.
 rewrite !map_cat.
 have Tail:map(head [::])(if MemoryQueueHistory.MemoryQueueHistory.dequeue ev then behead words else words)=
 map label_width(if MemoryQueueHistory.MemoryQueueHistory.dequeue ev then behead labels else labels).
 { case Dequeue:(MemoryQueueHistory.MemoryQueueHistory.dequeue ev);last exact Old.
   by rewrite !map_drop -Old. }
 rewrite Tail. case Enqueue:(MemoryQueueHistory.MemoryQueueHistory.enqueue ev);last reflexivity.
 cbn. by rewrite (New Enqueue).
Qed.
Lemma advance_present ev entry labels :
 List.Forall present labels ->(MemoryQueueHistory.MemoryQueueHistory.enqueue ev=true ->present entry) ->
 List.Forall present(advance_labels ev entry labels).
Proof.
 move=> Old New. unfold advance_labels.
 case Normal:(MemoryQueueHistory.MemoryQueueHistory.normal ev);last constructor.
 apply List.Forall_app. split.
 - case Dequeue:(MemoryQueueHistory.MemoryQueueHistory.dequeue ev);last exact Old.
   destruct labels;first constructor. inversion Old;assumption.
 - case Enqueue:(MemoryQueueHistory.MemoryQueueHistory.enqueue ev);last constructor.
   constructor;[exact(New Enqueue)|constructor].
Qed.
Inductive history(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices):nat->LoCircuit.LoCircuit.circuit_state->EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture->seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)->Prop :=
| history_first : forall initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1 [::lo_module_0] 0%num [::] initial inputs false=Some states ->
 history q choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None [::]
| history_next : forall k older i0 s0 i1 s1 tokens stores entry labels
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 history q choices k s0 tokens stores entry labels ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 history q choices k.+1 s1 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
 (advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels).
Theorem projects_same_joint q choices k states tokens stores entry labels :
 history q choices k states tokens stores entry labels ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels v0 v1 History IH Evaluate].
 - exact(EXMemoryReportJointHistory.EXMemoryReportJointHistory.history_first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact(EXMemoryReportJointHistory.EXMemoryReportJointHistory.history_next choices k older i0 s0 i1 s1 tokens stores entry v0 v1 IH Evaluate).
Qed.
Theorem same_joint_has_queue q choices k states tokens stores entry :
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry ->exists labels,history q choices k states tokens stores entry labels.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry v0 v1 History IH Evaluate].
 - exists [::]. exact(history_first q choices initial_inputs initial k inputs states view Initialize Evaluate).
 - destruct IH as [labels Previous].
   eexists. exact(history_next q choices k older i0 s0 i1 s1 tokens stores entry labels v0 v1 Previous Evaluate).
Qed.
Lemma lsb_true_nonzero word : lsb word=true ->is_zero word=false.
Proof. destruct word as [|b rest];first discriminate. destruct b;cbn [lsb splitlsb split_head] in *;first reflexivity. discriminate. Qed.
Theorem actual_labelled_widths q choices k states tokens stores entry labels :
 history q choices k states tokens stores entry labels ->
 exists state,LoCircuit.LoCircuit.state_at [::] states=Some state /\
 widths(MemoryQueueHistory.MemoryQueueHistory.next_contents q state)=map label_width labels /\ List.Forall present labels.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels v0 v1 History IH Evaluate].
 - exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   have [old [Root Zero]]:=MemoryQueueInitial.MemoryQueueInitial.initial_controls choices initial_inputs initial Initialize.
   have First:=MemoryQueueInitial.MemoryQueueInitial.first_state_step q choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states view old Root Zero Evaluate.
   have Fire:=MemoryQueueFirstNoEnqueue.MemoryQueueFirstNoEnqueue.first_enqueue_false q choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view Initialize.
   have NoEnqueue:MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=false.
   { change(lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false). by rewrite Fire. }
   rewrite First. unfold MemoryQueueHistory.MemoryQueueHistory.advance. rewrite NoEnqueue.
   case Normal:(MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)));last by split;[reflexivity|constructor].
   case Dequeue:(MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)));split;try reflexivity;constructor.
 - destruct IH as [state [Root [Widths Present]]].
   have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Actual. inversion Actual;subst state.
   have Joint:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.history_next choices k older i0 s0 i1 s1 tokens stores entry v0 v1
    (projects_same_joint q choices k s0 tokens stores entry labels History)Evaluate.
   have Accepted:MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=true ->
    exists e,EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry=Some e /\
    head [::](MemoryQueueHistory.MemoryQueueHistory.payload(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)))=label_width(Some e).
   { move=> Enqueue.
     have Active:is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store v1))=false.
     { apply lsb_true_nonzero. exact Enqueue. }
     have [e [At Width]]:=EXMemoryReportAcceptedOrigin.EXMemoryReportAcceptedOrigin.accepted_labelled_payload
      q choices k.+1(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1
      (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)
      (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)v0 v1 Joint Active.
     exists e. split;first exact At.
     change(head [::](MemoryQueueContentsEdge.MemoryQueueContentsEdge.incoming q(ActualRegisterLane.ActualRegisterLane.lane_store v1))=label_width(Some e)).
     destruct q;exact Width. }
   exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   split.
   + rewrite (MemoryQueueHistory.MemoryQueueHistory.successful_state_step q choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Evaluate).
     apply advance_widths;first exact Widths.
     move=> Enqueue. have [e [At Width]]:=Accepted Enqueue. by rewrite At.
   + apply advance_present;first exact Present.
     move=> Enqueue. have [e [At Width]]:=Accepted Enqueue. by exists e.
Qed.
Print Assumptions projects_same_joint.
Print Assumptions same_joint_has_queue.
Print Assumptions actual_labelled_widths.
End EXMemoryReportQueueHistory.
