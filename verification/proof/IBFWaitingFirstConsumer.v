From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CFNoCaptureControlFacts IMCFCaptureControlFacts IBFWaitingStateHold IBFWaitingPCRHold.
Module IBFWaitingFirstConsumer.











(* A segment records actual successful S edges. It is not manufactured by
   identifying two arbitrary histories whose source cycle happens to match. *)
Inductive segment choices initial whole:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->Prop:=
| segment_here:forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->segment choices initial whole current current
| followed:forall start before after records,
 segment choices initial whole start before ->NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 segment choices initial whole start after.
Inductive quiet choices initial whole:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->Prop:=
| same:forall current,quiet choices initial whole current current
| advance:forall start before after records,
 quiet choices initial whole start before ->NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 47254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 47215%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 quiet choices initial whole start after.
Theorem no_capture_waiting choices initial whole before after records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 1343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 47254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 47215%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
Proof.
 move=>Execution Link Reset Flush NoCapture Waiting.
 have[NoFire[Mask IBFReset]]:=NutProof.CFNoCaptureControlFacts.CFNoCaptureControlFacts.actual_no_capture choices initial whole before records Execution Reset Flush NoCapture.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 destruct Waiting as[State|State].
 - left. exact(NutProof.IBFWaitingStateHold.IBFWaitingStateHold.actual_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 false State NoFire Mask IBFReset).
 - right. exact(NutProof.IBFWaitingStateHold.IBFWaitingStateHold.actual_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 true State NoFire Mask IBFReset).
Qed.
Theorem quiet_waiting choices initial whole start current:
 quiet choices initial whole start current ->NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start)) ->
 NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Path. induction Path as[current|start before after records Path IH Execution Link Eval Reset Flush NoCapture];move=>Seed;first exact Seed.
 exact(no_capture_waiting choices initial whole before after records Execution Link Reset Flush NoCapture(IH Seed)).
Qed.
Theorem quiet_span choices initial whole start current:
 quiet choices initial whole start current ->NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start)) ->
 NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.span choices initial whole start current.
Proof.
 move=>Path. induction Path as[current|start before after records Path IH Execution Link Eval Reset Flush NoCapture];move=>Seed;first exact(NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.here choices initial whole current).
 exact(NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.step choices initial whole start before after records(IH Seed)Execution Link(quiet_waiting choices initial whole start before Path Seed)).
Qed.
Theorem search choices initial whole start current:
 segment choices initial whole start current ->
 quiet choices initial whole start current \/
 exists pivot,quiet choices initial whole start pivot /\segment choices initial whole pivot current /\
 (NutProof.IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)) \/NutProof.CFNoCaptureControlFacts.CFNoCaptureControlFacts.canceled(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))).
Proof.
 move=>Path. induction Path as[current records Execution|start before after records Path IH Execution Link Eval].
 - left. exact(same choices initial whole current).
 - destruct IH as[Quiet|[pivot[Quiet[Suffix Event]]]].
   + have Cases:=NutProof.CFNoCaptureControlFacts.CFNoCaptureControlFacts.classify(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
     destruct Cases as[Cancel|[Capture|[Reset[Flush NoCapture]]]].
     * right. exists before. split;first exact Quiet. split;last by right.
       exact(followed choices initial whole before before after records(segment_here choices initial whole before records Execution)Execution Link Eval).
     * right. exists before. split;first exact Quiet. split;last by left.
       exact(followed choices initial whole before before after records(segment_here choices initial whole before records Execution)Execution Link Eval).
     * left. exact(advance choices initial whole start before after records Quiet Execution Link Eval Reset Flush NoCapture).
   + right. exists pivot. split;first exact Quiet. split;last exact Event.
     exact(followed choices initial whole pivot before after records Suffix Execution Link Eval).
Qed.
Lemma captured_pc choices initial whole start pivot:
 quiet choices initial whole start pivot ->NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start)) ->
 NutProof.IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)) ->
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start))).
Proof.
 move=>Quiet Seed[Reset[Flush Capture]].
 exact(NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.emission choices initial whole start pivot(quiet_span choices initial whole start pivot Quiet Seed)
 (quiet_waiting choices initial whole start pivot Quiet Seed)(NutProof.CFNoCaptureControlFacts.CFNoCaptureControlFacts.clear_frontend_mask(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)Flush)).
Qed.
(* Search does not assume eventual ready. A finite prefix either has a true
   first waiting consumer/cancellation, or remains a pending quiet span. *)
Definition consumed choices(start pivot:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 NutProof.IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)) /\
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start))).
Definition pending choices(current pivot:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 pivot=current /\NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) /\
 ~NutProof.IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) /\ ~NutProof.CFNoCaptureControlFacts.CFNoCaptureControlFacts.canceled(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Theorem first_consumer choices initial whole start current:
 segment choices initial whole start current ->NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start)) ->
 exists pivot,quiet choices initial whole start pivot /\segment choices initial whole pivot current /\
 (NutProof.CFNoCaptureControlFacts.CFNoCaptureControlFacts.canceled(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)) \/consumed choices start pivot \/pending choices current pivot).
Proof.
 move=>Path Seed. have Found:=search choices initial whole start current Path.
 destruct Found as[Quiet|[pivot[Quiet[Suffix[Capture|Cancel]]]]].
 - have Cases:=NutProof.CFNoCaptureControlFacts.CFNoCaptureControlFacts.classify(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
   have CurrentExecution:exists records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records.
   { induction Path as[current records Execution|start before after records Old IH Execution Link Eval].
     - by exists records.
     - eexists. exact(NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial whole before after records Execution Link Eval). }
   have[records Execution]:=CurrentExecution.
   exists current. split;first exact Quiet. split;first exact(segment_here choices initial whole current records Execution).
   destruct Cases as[Cancel|[Capture|[Reset[Flush NoCapture]]]].
   + left. exact Cancel.
   + right. left. exact(conj Capture(captured_pc choices initial whole start current Quiet Seed Capture)).
   + right. right. split;first reflexivity. split;first exact(quiet_waiting choices initial whole start current Quiet Seed).
     split.
     * move=>[_[_ Cap]]. rewrite NoCapture in Cap. discriminate Cap.
     * move=>[Bad|Bad];[rewrite Reset in Bad|rewrite Flush in Bad];discriminate Bad.
 - exists pivot. split;first exact Quiet. split;first exact Suffix.
   right. left. exact(conj Capture(captured_pc choices initial whole start pivot Quiet Seed Capture)).
 - exists pivot. split;first exact Quiet. split;first exact Suffix. left. exact Cancel.
Qed.
Definition cursor_consumed choices(cursor pivot:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 NutProof.IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)) /\
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))).
Theorem extra_cursor_consumer choices initial whole cursor first current:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole cursor first ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=from_nat 2 1 ->
 Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=from_nat 3 6 ->
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=[::false] ->
 Store.acc 46570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=[::true] ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=[::false] ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor)))=true ->
 segment choices initial whole first current ->
 exists pivot,quiet choices initial whole first pivot /\segment choices initial whole pivot current /\
 (NutProof.CFNoCaptureControlFacts.CFNoCaptureControlFacts.canceled(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)) \/cursor_consumed choices cursor pivot \/pending choices current pivot).
Proof.
 move=>Link State Offset Ordinary Input Mask Reset Path.
 have[_[Saved Entered]]:=IBFExtraSixActualCarry.IBFExtraSixActualCarry.actual_step choices initial whole cursor first Link State Offset Ordinary Input Mask Reset.
 have Seed:NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices first)).
 { unfold NutProof.IBFWaitingPCRHold.IBFWaitingPCRHold.waiting. case Branch:(nth false(Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor)))2)in Entered;[right|left];exact Entered. }
 have[pivot[Quiet[Suffix Event]]]:=first_consumer choices initial whole first current Path Seed.
 exists pivot. split;first exact Quiet. split;first exact Suffix.
 destruct Event as[Cancel|[[Capture Value]|Pending]].
 - left. exact Cancel.
 - right. left. split;first exact Capture.
   by rewrite Saved NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Value.
 - right. right. exact Pending.
Qed.
Print Assumptions extra_cursor_consumer.
Print Assumptions first_consumer.
End IBFWaitingFirstConsumer.
