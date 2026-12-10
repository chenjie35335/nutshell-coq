From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchPhysicalRequestOrder FetchQueueTaggedFIFOHandshakeClockStep FetchQueueTaggedInputHead DUTIBFControlFields.
Module IMFetchReadyRequestConsume.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module O:=IMFetchPhysicalRequestOrder.IMFetchPhysicalRequestOrder.
Module G:=FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.
Module Clock:=FetchQueueTaggedFIFOHandshakeClockStep.FetchQueueTaggedFIFOHandshakeClockStep.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module R:=FetchQueueRingAlgebra.FetchQueueRingAlgebra.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Theorem actual_consumption choices reset_sample initial whole before after cache relay q first records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->F.flow choices initial whole before cache relay q first ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=false ->
 Store.acc 46318%num(A.lane_store(P.actual choices before))=[::true] ->
 Store.acc 46399%num(A.lane_store(P.actual choices before))=[::false] ->
 Store.acc 46316%num(A.lane_store(P.actual choices before))=[::false] ->
 exists entry rest qnext,
 O.queued choices before q=Some entry::rest /\
 F.flow choices initial whole after
 (T.next_cache(P.cycle choices before)(A.lane_store(P.actual choices before))cache relay)
 (T.next_relay(P.cycle choices before)(A.lane_store(P.actual choices before))relay)qnext first /\
 O.queued choices after qnext=rest++
 (if ~~is_zero(Store.acc 48096%num(A.lane_store(P.actual choices before)))
 then[::Some(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache)]else[::]).
Proof.
 move=>Init Domain Flow Execution Link Active ReadyWord ResetClear FlushClear.
 have[Joint _]:=F.facts _ _ _ _ _ _ _ _ Flow.
 have Queue:=proj1(proj1(proj1(proj1 Joint))).
 have Good:=proj1(proj2 Queue).
 have[head[tail[maybe[valid[ready[reset[flush Facts]]]]]]]:=
 Clock.actual_link_order choices initial whole before after(fun _=>True)q cache Link Good.
 destruct Facts as[HB[TB[HW[TW[FW[Ready[Input[Enq[Reset[Flush[AH[AT[AF[HN[TN Order]]]]]]]]]]]]]]].
 have ReadyTrue:ready=true by rewrite ReadyWord in Ready;injection Ready.
 have ResetFalse:reset=false by rewrite ResetClear in Reset;injection Reset.
 have FlushFalse:flush=false by rewrite FlushClear in Flush;injection Flush.
 subst ready reset flush.
 have Valid:=A.lane_reference_connection(P.actual choices before)46570%num 46569%num 1
 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Empty:R.empty head tail maybe=false.
 { rewrite Valid Input in Active. destruct(R.empty head tail maybe);[discriminate Active|reflexivity]. }
 have[head0[enq0[reset0[Bound[Head[Enqueue[Reset0 Next]]]]]]]:=
 IMFetchNonemptyRequestTagsStep.IMFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Init Domain Execution Link Joint.
 have HeadSame:head0=head.
 { have Words:=Logic.eq_trans(Logic.eq_sym Head)HW. have Numbers:=f_equal to_nat Words.
   by rewrite(@to_nat_from_nat_bounded 2 head0 Bound)(@to_nat_from_nat_bounded 2 head HB)in Numbers. }
 have EnqSame:enq0=R.enqueue head tail maybe valid by rewrite Enqueue in Enq;injection Enq.
 have ResetSame:reset0=false by rewrite Reset0 in ResetClear;injection ResetClear.
 subst head0 enq0 reset0.
 have Future:=F.step choices initial whole before after cache relay q first records head(R.enqueue head tail maybe valid)false Flow Execution Link HB HW Enqueue Reset0 Next.
 have Current:O.queued choices before q=G.ordered head tail maybe q.
 { rewrite /O.queued HW TW FW(@to_nat_from_nat_bounded 2 head HB)(@to_nat_from_nat_bounded 2 tail TB). by destruct maybe. }
 have Owner:=FetchQueueTaggedInputHead.FetchQueueTaggedInputHead.actual_input_owner(P.cycle choices before)cache relay q(P.actual choices before)(proj1(proj1(proj1 Joint)))Active.
 destruct Owner as[hh[tt[mm[entry[rest Owner]]]]].
 destruct Owner as[H0[T0[HWord[TWord[FWord[Nonempty[At[Old RestFacts]]]]]]]].
 have SameHead:O.queued choices before q=Some entry::rest.
 { rewrite /O.queued HWord TWord FWord(@to_nat_from_nat_bounded 2 _ H0)(@to_nat_from_nat_bounded 2 _ T0).
   destruct mm;exact Old. }
 exists entry,rest,(J.update q false head(R.enqueue head tail maybe valid)(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache)).
 split;first exact SameHead. split;first exact Future.
 rewrite /O.queued Order /R.dequeue Empty /=.
 rewrite -Current SameHead /= Enq.
 by destruct(R.enqueue head tail maybe valid).
Qed.
Print Assumptions actual_consumption.
End IMFetchReadyRequestConsume.
