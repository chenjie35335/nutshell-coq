From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchRequestNoPopAnchor IMCFetchRequestHeadChainFields IBFWaitingFirstConsumer.
Module IMCFetchNextInputSpan.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Inductive quiet choices initial whole:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->Prop:=
| same:forall current,quiet choices initial whole current current
| step:forall first before after records,
 quiet choices initial whole first before ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->quiet choices initial whole first after.
Theorem preserve choices reset_sample initial whole first current anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->quiet choices initial whole first current ->
 forall cache relay q seed pending,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole first cache relay q seed pending ->
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices first q++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices first) ->
 exists cache1 relay1 q1 pending1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache1 relay1 q1 seed pending1 /\
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices current q1++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending1)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices current).
Proof.
 move=>Init Domain Path. induction Path as[current|first before after records Path IH Run Link Eval NoInput Clear];move=>cache relay q seed pending Trace Chain.
 - exists cache,relay,q,pending. exact(conj Trace Chain).
 - have[cache0[relay0[q0[pending0[Trace0 Chain0]]]]]:=IH cache relay q seed pending Trace Chain.
   exact(IMCFetchRequestNoPopAnchor.IMCFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache0 relay0 q0 seed pending0 anchor Init Domain Run Trace0 Chain0 Link Clear(or_introl NoInput)).
Qed.
Theorem actual_input_pc choices reset_sample initial whole current cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache relay q seed pending ->
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices current q++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices current) ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=anchor.
Proof.
 move=>Init Domain Trace Chain Valid.
 have[entry[rest[id[request[Queue[Tag[Accepted[PC[NPC Tail]]]]]]]]]:=IMCFetchRequestHeadChainFields.IMCFetchRequestHeadChainFields.actual_head choices reset_sample initial whole current cache relay q seed pending Init Domain Trace Valid.
 unfold IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued in Chain. rewrite Queue /= Tag in Chain. destruct Chain as[Head Rest].
 exact(Logic.eq_trans PC(Logic.eq_sym Head)).
Qed.
Theorem search choices initial whole first current:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first current ->quiet choices initial whole first current \/
 exists pivot,quiet choices initial whole first pivot /\IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole pivot current /\
 (is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)))=false \/IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=true).
Proof.
 move=>Path. induction Path as[current records Run|first before after records Path IH Run Link Eval].
 - left. exact(same choices initial whole current).
 - destruct IH as[Quiet|[pivot[Quiet[Suffix Event]]]].
   + case Cancel:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
     * right. exists before. split;first exact Quiet. split;last by right.
       exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.followed choices initial whole before before after records(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment_here choices initial whole before records Run)Run Link Eval).
     * case Input:(is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))).
       -- left. exact(step choices initial whole first before after records Quiet Run Link Eval Input Cancel).
       -- right. exists before. split;first exact Quiet. split;last by left.
          exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.followed choices initial whole before before after records(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment_here choices initial whole before records Run)Run Link Eval).
   + right. exists pivot. split;first exact Quiet. split;last exact Event.
     exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.followed choices initial whole pivot before after records Suffix Run Link Eval).
Qed.
Theorem segment_run choices initial whole first current:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first current ->exists records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records.
Proof.
 move=>Path. induction Path as[current records Run|first before after records Path IH Run Link Eval].
 - by exists records.
 - eexists. exact(LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial whole before after records Run Link Eval).
Qed.
Theorem first_input choices reset_sample initial whole first current cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first current ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole first cache relay q seed pending ->
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices first q++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices first) ->
 exists pivot cache1 relay1 q1 pending1,
 quiet choices initial whole first pivot /\IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole pivot current /\
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole pivot cache1 relay1 q1 seed pending1 /\
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices pivot q1++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending1)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices pivot) /\
 (IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=true \/
 (is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)))=false /\Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=anchor) \/
 (pivot=current /\is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)))=true /\IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=false)).
Proof.
 move=>Init Domain Path Trace Chain. have Found:=search choices initial whole first current Path.
 destruct Found as[Quiet|[pivot[Quiet[Suffix Event]]]].
 - have[cache1[relay1[q1[pending1[Trace1 Chain1]]]]]:=preserve choices reset_sample initial whole first current anchor Init Domain Quiet cache relay q seed pending Trace Chain.
   have[records Run]:=segment_run _ _ _ _ _ Path.
   exists current,cache1,relay1,q1,pending1.
   split;first exact Quiet. split;first exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment_here choices initial whole current records Run).
   split;first exact Trace1. split;first exact Chain1.
   case Cancel:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)));first by left.
   case Input:(is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
   + right;right. repeat split;reflexivity.
   + right;left. split;first reflexivity.
     exact(actual_input_pc choices reset_sample initial whole current cache1 relay1 q1 seed pending1 anchor Init Domain Trace1 Chain1 Input).
 - have[cache1[relay1[q1[pending1[Trace1 Chain1]]]]]:=preserve choices reset_sample initial whole first pivot anchor Init Domain Quiet cache relay q seed pending Trace Chain.
   exists pivot,cache1,relay1,q1,pending1. split;first exact Quiet. split;first exact Suffix.
   split;first exact Trace1. split;first exact Chain1.
   destruct Event as[Input|Cancel];last by left.
   right;left. split;first exact Input.
   exact(actual_input_pc choices reset_sample initial whole pivot cache1 relay1 q1 seed pending1 anchor Init Domain Trace1 Chain1 Input).
Qed.
End IMCFetchNextInputSpan.
