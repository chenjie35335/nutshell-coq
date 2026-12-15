From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMCExtraSixQueueGood IMCExtraSixCompressedHoldControl IMCExtraSixCompressedTagHold IBFWaitingFirstConsumer CFNoCaptureControlFacts IBFCompressedPacketActualReady FetchQueueSamePacketHold FetchQueueRetainedInputValid IBFExtraWaitingPCSources FetchResetAliases FetchRedirectCancellation IMCFrontendSegmentFacts.
Module IMCExtraSixCompressedFirstConsumer.
Definition seed store:Prop:=Store.acc 51294%num store=from_nat 2 1 /\Store.acc 51292%num store=from_nat 3 6 /\Store.acc 51324%num store=[::true] /\Store.acc 46570%num store=[::true].
Theorem no_capture_step choices initial whole before after records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 47254%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 47215%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 seed(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 seed(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) /\
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
Proof.
 move=>Run Link Reset Flush NoCapture[State[Offset[Compressed Input]]].
 have[NoFire[Mask ResetIBF]]:=CFNoCaptureControlFacts.CFNoCaptureControlFacts.actual_no_capture choices initial whole before records Run Reset Flush NoCapture.
 have Effective:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.effective_six(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Offset.
 have Ready:=IBFCompressedPacketActualReady.IBFCompressedPacketActualReady.actual_ready(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)true true true State Effective Compressed Input Mask.
 have NoReady:Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false].
 { rewrite Ready. change([::(lsb(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))&&lsb(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))&&true]=[::false]). by rewrite andbT andbC NoFire. }
 have QueueReset:Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false].
 { have Clear:is_zero(Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true by rewrite(FetchResetAliases.FetchResetAliases.queue_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))-(FetchResetAliases.FetchResetAliases.shared_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
   have Width:size(Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))= 1 by rewrite(FetchResetAliases.FetchResetAliases.queue_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(FetchResetAliases.FetchResetAliases.core_source(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   have[b Word]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ Width.
   rewrite Word in Clear. destruct b;[discriminate Clear|exact Word]. }
 have QueueFlush:Store.acc 46316%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false].
 { have[Q[Front _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
   rewrite Front in Flush. case Clear:(is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Flush;last discriminate Flush. by rewrite Q Clear. }
 have[source Good]:=IMCExtraSixQueueGood.IMCExtraSixQueueGood.actual_good choices initial whole before records Run.
 have Active:is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false by rewrite Input.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
 have[S1 O1]:=IMCExtraSixCompressedHoldControl.IMCExtraSixCompressedHoldControl.actual_two_views choices _ _ _ _ _ _ _ v0 v1 State Offset Compressed Input NoFire Mask ResetIBF.
 have Data:=FetchQueueSamePacketHold.FetchQueueSamePacketHold.actual_two_views choices _ _ _ _ _ _ _ v0 v1(fun _=>True)source Good Active NoReady QueueReset QueueFlush 0 Logic.eq_refl.
 have PC:=FetchQueueSamePacketHold.FetchQueueSamePacketHold.actual_two_views choices _ _ _ _ _ _ _ v0 v1(fun _=>True)source Good Active NoReady QueueReset QueueFlush 1 Logic.eq_refl.
 have Input1:=FetchQueueRetainedInputValid.FetchQueueRetainedInputValid.actual_two_views choices _ _ _ _ _ _ _ v0 v1(fun _=>True)source Good Active NoReady QueueReset QueueFlush.
 have Tag:=IMCExtraSixCompressedTagHold.IMCExtraSixCompressedTagHold.same_packet_tag choices _ _ _ _ _ _ _ v0 v1 State Offset S1 O1 Data.
 split;last exact PC. unfold seed. exact(conj S1(conj O1(conj(Logic.eq_trans Tag Compressed)Input1))).
Qed.
Theorem quiet_hold choices initial whole start current:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole start current ->seed(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start)) ->
 seed(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) /\Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start)).
Proof.
 move=>Path. induction Path as[current|start before after records Path IH Run Link Eval Reset Flush NoCapture];move=>Seed.
 - exact(conj Seed Logic.eq_refl).
 - have[Seed0 PC0]:=IH Seed.
   have[Seed1 PC1]:=no_capture_step choices initial whole before after records Run Link Reset Flush NoCapture Seed0.
   exact(conj Seed1(Logic.eq_trans PC1 PC0)).
Qed.
Lemma quiet_cursor_pc choices initial whole start current:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole start current ->seed(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start)) ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start))=[::false] ->
 is_zero(Store.acc 47254%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start))).
Proof.
 move=>Quiet Seed Mask0 Clear.
 have[[State1[Offset1 Rest]]PC]:=quiet_hold choices initial whole start current Quiet Seed.
 destruct Seed as[State0[Offset0 Rest0]].
 have Mask1:=CFNoCaptureControlFacts.CFNoCaptureControlFacts.clear_frontend_mask(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Clear.
 rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)State1 Mask1)(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start)State0 Mask0)Offset1 Offset0 PC.
 apply Logic.eq_sym. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat !size_extract.
Qed.
Definition compressed_pending choices(current pivot:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 pivot=current /\seed(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) /\~IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) /\~CFNoCaptureControlFacts.CFNoCaptureControlFacts.canceled(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Theorem actual_consumer choices initial whole inputpivot current:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole inputpivot current ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot))=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot))=from_nat 3 6 ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot))=[::true] ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot))=[::true] ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot))=[::false] ->
 exists cfpivot,IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole inputpivot cfpivot /\IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole cfpivot current /\
 (CFNoCaptureControlFacts.CFNoCaptureControlFacts.canceled(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cfpivot)) \/
 (IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cfpivot)) /\Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cfpivot))=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot)))) \/compressed_pending choices current cfpivot).
Proof.
 move=>Path State Offset Tag Input Mask.
 have Seed:seed(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot)):=conj State(conj Offset(conj Tag Input)).
 have Found:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.search choices initial whole inputpivot current Path.
 destruct Found as[Quiet|[pivot[Quiet[Suffix[Capture|Cancel]]]]].
 - have[records Run]:=IMCFrontendSegmentFacts.IMCFrontendSegmentFacts.execution choices initial whole inputpivot current Path.
   exists current. split;first exact Quiet. split;first exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment_here choices initial whole current records Run).
   have Cases:=CFNoCaptureControlFacts.CFNoCaptureControlFacts.classify(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
   destruct Cases as[Cancel|[Capture|[Reset[Flush NoCapture]]]].
   + left. exact Cancel.
   + right;left. split;first exact Capture. exact(quiet_cursor_pc choices initial whole inputpivot current Quiet Seed Mask(proj1(proj2 Capture))).
   + right;right. split;first reflexivity. split;first exact(proj1(quiet_hold choices initial whole inputpivot current Quiet Seed)). split.
     * move=>[_[_ Bad]]. rewrite NoCapture in Bad. discriminate Bad.
     * move=>[Bad|Bad];[rewrite Reset in Bad|rewrite Flush in Bad];discriminate Bad.
 - exists pivot. split;first exact Quiet. split;first exact Suffix. right;left. split;first exact Capture. exact(quiet_cursor_pc choices initial whole inputpivot pivot Quiet Seed Mask(proj1(proj2 Capture))).
 - exists pivot. exact(conj Quiet(conj Suffix(or_introl Cancel))).
Qed.
End IMCExtraSixCompressedFirstConsumer.
