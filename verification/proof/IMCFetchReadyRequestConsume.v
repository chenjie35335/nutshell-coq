From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchPhysicalRequestOrder FetchQueueTaggedFIFOHandshakeClockStep FetchQueueTaggedInputHead DUTIBFControlFields.
Module IMCFetchReadyRequestConsume.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_consumption choices reset_sample initial whole before after cache relay q first records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.flow choices initial whole before cache relay q first ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] ->
 Store.acc 46316%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] ->
 exists entry rest qnext,
 IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices before q=Some entry::rest /\
 IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.flow choices initial whole after
 (FetchRequestTagHistory.FetchRequestTagHistory.next_cache(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache relay)
 (FetchRequestTagHistory.FetchRequestTagHistory.next_relay(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))relay)qnext first /\
 IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices after qnext=rest++
 (if ~~is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))
 then[::Some(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache)]else[::]).
Proof.
 move=>Init Domain Flow Execution Link Active ReadyWord ResetClear FlushClear.
 have[Joint _]:=IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.facts _ _ _ _ _ _ _ _ Flow.
 have Queue:=proj1(proj1(proj1(proj1 Joint))).
 have Good:=proj1(proj2 Queue).
 have[head[tail[maybe[valid[ready[reset[flush Facts]]]]]]]:=
 FetchQueueTaggedFIFOHandshakeClockStep.FetchQueueTaggedFIFOHandshakeClockStep.actual_link_order choices initial whole before after(fun _=>True)q cache Link Good.
 destruct Facts as[HB[TB[HW[TW[FW[Ready[Input[Enq[Reset[Flush[AH[AT[AF[HN[TN Order]]]]]]]]]]]]]]].
 have ReadyTrue:ready=true by rewrite ReadyWord in Ready;injection Ready.
 have ResetFalse:reset=false by rewrite ResetClear in Reset;injection Reset.
 have FlushFalse:flush=false by rewrite FlushClear in Flush;injection Flush.
 subst ready reset flush.
 have Valid:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46570%num 46569%num 1
 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Empty:FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe=false.
 { rewrite Valid Input in Active. destruct(FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe);[discriminate Active|reflexivity]. }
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
 rewrite /IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued Order /FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue Empty /=.
 rewrite -Current SameHead /= Enq.
 by destruct(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid).
Qed.
End IMCFetchReadyRequestConsume.
