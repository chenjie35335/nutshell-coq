From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchPhysicalRequestOrder FetchQueueTaggedFIFOHandshakeClockStep FetchQueueTaggedInputHead DUTIBFControlFields IBFWaitingTwoInputHold IMCCaptureControlFacts IBFWaitingConsumerStep FetchQueueSamePacketHold FetchQueueRetainedInputValid.
Module IMCWaitingTwoRetainedRequest.
Theorem actual_consumption choices reset_sample initial whole before after cache relay q first records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.flow choices initial whole before cache relay q first ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 2 ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2 1 /\
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 3 2 /\
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=[::true] /\
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) /\
 exists entry rest qnext,
 IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices before q=Some entry::rest /\
 IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.flow choices initial whole after
 (FetchRequestTagHistory.FetchRequestTagHistory.next_cache(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache relay)
 (FetchRequestTagHistory.FetchRequestTagHistory.next_relay(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))relay)qnext first /\
 IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices after qnext=(Some entry::rest)++
 (if ~~is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))
 then[::Some(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache)]else[::]).
Proof.
 move=>Init Domain Flow Execution Link Capture State.
 have[V0[R0[Input[Mask[Reset[ResetClear FlushClear]]]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole before records Execution Capture.
 have Active:is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false by rewrite Input.
 have ReadyWord:=IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.actual_no_input_ready(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Input Mask.
 have Fire:(lsb(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))&&lsb(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))=true by rewrite V0 R0.
 have NextStateAndOffset:Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2 1 /\Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 3 2.
 { have ResetIBF:=Reset.
   destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Trace].
   have[State1 Offset1]:=IBFWaitingConsumerStep.IBFWaitingConsumerStep.actual_two_views choices _ _ _ _ _ _ _ v0 v1 false State Fire Mask ResetIBF.
   exact(conj State1(Offset1 Logic.eq_refl)). }

 have[Joint _]:=IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.facts _ _ _ _ _ _ _ _ Flow.
 have Queue:=proj1(proj1(proj1(proj1 Joint))).
 have Good:=proj1(proj2 Queue).
 have Retained:Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) /\Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=[::true].
 { destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Trace].
   split.
   - exact(FetchQueueSamePacketHold.FetchQueueSamePacketHold.actual_two_views choices _ _ _ _ _ _ _ v0 v1(fun _=>True)(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.erase q)Good Active ReadyWord ResetClear FlushClear 1 Logic.eq_refl).
   - exact(FetchQueueRetainedInputValid.FetchQueueRetainedInputValid.actual_two_views choices _ _ _ _ _ _ _ v0 v1(fun _=>True)(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.erase q)Good Active ReadyWord ResetClear FlushClear). }
 split;first exact(proj1 NextStateAndOffset). split;first exact(proj2 NextStateAndOffset).
 split;first exact(proj2 Retained). split;first exact(proj1 Retained).
 have[head[tail[maybe[valid[ready[reset[flush Facts]]]]]]]:=
 FetchQueueTaggedFIFOHandshakeClockStep.FetchQueueTaggedFIFOHandshakeClockStep.actual_link_order choices initial whole before after(fun _=>True)q cache Link Good.
 destruct Facts as[HB[TB[HW[TW[FW[Ready[QueueInput[Enq[ClockReset[ClockFlush[AH[AT[AF[HN[TN Order]]]]]]]]]]]]]]].
 have ReadyFalse:ready=false by rewrite ReadyWord in Ready;injection Ready.
 have ResetFalse:reset=false by rewrite ResetClear in ClockReset;injection ClockReset.
 have FlushFalse:flush=false by rewrite FlushClear in ClockFlush;injection ClockFlush.
 subst ready reset flush.
 have Valid:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46570%num 46569%num 1
 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Empty:FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe=false.
 { rewrite Valid QueueInput in Active. destruct(FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe);[discriminate Active|reflexivity]. }
 have[head0[enq0[reset0[Bound[Head[Enqueue[Reset0 Next]]]]]]]:=
 IMCFetchNonemptyRequestTagsStep.IMCFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Init Domain Execution Link Joint.
 have HeadSame:head0=head.
 { have Words:=Logic.eq_trans(Logic.eq_sym Head)HW. have Numbers:=f_equal to_nat Words.
   by rewrite(@to_nat_from_nat_bounded 2 head0 Bound)(@to_nat_from_nat_bounded 2 head HB)in Numbers. }
 have EnqSame:enq0=FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid by rewrite Enqueue in Enq;injection Enq.
 have ResetSame:reset0=false by rewrite Reset0 in ResetClear;injection ResetClear.
 subst head0 enq0 reset0.
 have Future:=IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.step choices initial whole before after cache relay q first records head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)false Flow Execution Link HB HW Enqueue Reset0 Next.
 have Current:IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices before q=FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.ordered head tail maybe q.
 { rewrite /IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued HW TW FW(@to_nat_from_nat_bounded 2 head HB)(@to_nat_from_nat_bounded 2 tail TB). by destruct maybe. }
 have Owner:=FetchQueueTaggedInputHead.FetchQueueTaggedInputHead.actual_input_owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)cache relay q(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(proj1(proj1(proj1 Joint)))Active.
 destruct Owner as[hh[tt[mm[entry[rest Owner]]]]].
 destruct Owner as[H0[T0[HWord[TWord[FWord[Nonempty[At[Old RestFacts]]]]]]]].
 have SameHead:IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices before q=Some entry::rest.
 { rewrite /IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued HWord TWord FWord(@to_nat_from_nat_bounded 2 _ H0)(@to_nat_from_nat_bounded 2 _ T0).
   destruct mm;exact Old. }
 exists entry,rest,(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q false head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache)).
 split;first exact SameHead. split;first exact Future.
 rewrite /IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued Order /FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue /=.
 rewrite -Current SameHead /= Enq.
 by destruct(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid).
Qed.
Print Assumptions actual_consumption.
End IMCWaitingTwoRetainedRequest.
