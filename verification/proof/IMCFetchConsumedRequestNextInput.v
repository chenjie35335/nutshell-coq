From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchNextInputSpan IMCFetchRequestConsumeAnchor IMCFetchRequestHeadChainFields.
Module IMCFetchConsumedRequestNextInput.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_next_input choices reset_sample initial whole before after current records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole after current ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] ->
 Store.acc 46316%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] ->
 exists entry rest id request pivot cache1 relay1 q1 pending1,
 IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices before q=Some entry::rest /\FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry=Some(id,request) /\
 IMCFetchNextInputSpan.IMCFetchNextInputSpan.quiet choices initial whole after pivot /\IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole pivot current /\
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole pivot cache1 relay1 q1 seed pending1 /\
 (IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=true \/
 (is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)))=false /\Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) \/
 (pivot=current /\is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)))=true /\IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=false)).
Proof.
 move=>Init Domain Run Trace Link Path Active Ready Reset Flush.
 have[entry0[rest0[id0[request0[Queue0[Tag0[Accepted[PC[NPC Tail]]]]]]]]]:=IMCFetchRequestHeadChainFields.IMCFetchRequestHeadChainFields.actual_head choices reset_sample initial whole before cache relay q seed pending Init Domain Trace Active.
 have[entry[rest[id[request[aftercache[afterrelay[afterq[afterpending[Queue[Tag[AfterTrace Anchor]]]]]]]]]]]:=IMCFetchRequestConsumeAnchor.IMCFetchRequestConsumeAnchor.actual_consumption choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link Active Ready Reset Flush.
 rewrite Queue0 in Queue. inversion Queue;subst entry rest.
 rewrite Tag0 in Tag. inversion Tag;subst id request.
 have[pivot[cache1[relay1[q1[pending1[Quiet[Suffix[PivotTrace[PivotAnchor Event]]]]]]]]]:=IMCFetchNextInputSpan.IMCFetchNextInputSpan.first_input choices reset_sample initial whole after current aftercache afterrelay afterq seed afterpending _ Init Domain Path AfterTrace Anchor.
 exists entry0,rest0,id0,request0,pivot,cache1,relay1,q1,pending1.
 split;first exact Queue0. split;first exact Tag0. split;first exact Quiet. split;first exact Suffix. split;first exact PivotTrace.
 destruct Event as[Cancel|[[Input PCAt]|Still]].
 - by left.
 - right;left. split;first exact Input. exact(Logic.eq_trans PCAt(Logic.eq_sym NPC)).
 - right;right. exact Still.
Qed.
End IMCFetchConsumedRequestNextInput.
