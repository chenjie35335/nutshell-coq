From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchRequestNoPopAnchor IMFetchRequestHeadChainFields IBFWaitingFirstConsumer.
Module IMFetchNextInputSpan.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module N:=IMFetchRequestNoPopAnchor.IMFetchRequestNoPopAnchor.
Module Fields:=IMFetchRequestHeadChainFields.IMFetchRequestHeadChainFields.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module Q:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Inductive quiet choices initial whole:P.point choices->P.point choices->Prop:=
| same:forall current,quiet choices initial whole current current
| step:forall first before after records,
 quiet choices initial whole first before ->S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=true ->
 C.cancel(A.lane_store(P.actual choices before))=false ->quiet choices initial whole first after.
Theorem preserve choices reset_sample initial whole first current anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->quiet choices initial whole first current ->
 forall cache relay q seed pending,H.history choices initial whole first cache relay q seed pending ->
 M.chain_from anchor(L.queued choices first q++L.pending_sources pending)(Q.pc choices first) ->
 exists cache1 relay1 q1 pending1,H.history choices initial whole current cache1 relay1 q1 seed pending1 /\
 M.chain_from anchor(L.queued choices current q1++L.pending_sources pending1)(Q.pc choices current).
Proof.
 move=>Init Domain Path. induction Path as[current|first before after records Path IH Run Link Eval NoInput Clear];move=>cache relay q seed pending Trace Chain.
 - exists cache,relay,q,pending. exact(conj Trace Chain).
 - have[cache0[relay0[q0[pending0[Trace0 Chain0]]]]]:=IH cache relay q seed pending Trace Chain.
   exact(N.actual_step choices reset_sample initial whole before after records cache0 relay0 q0 seed pending0 anchor Init Domain Run Trace0 Chain0 Link Clear(or_introl NoInput)).
Qed.
Theorem actual_input_pc choices reset_sample initial whole current cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->H.history choices initial whole current cache relay q seed pending ->
 M.chain_from anchor(L.queued choices current q++L.pending_sources pending)(Q.pc choices current) ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current)))=false ->Store.acc 46566%num(A.lane_store(P.actual choices current))=anchor.
Proof.
 move=>Init Domain Trace Chain Valid.
 have[entry[rest[id[request[Queue[Tag[Accepted[PC[NPC Tail]]]]]]]]]:=Fields.actual_head choices reset_sample initial whole current cache relay q seed pending Init Domain Trace Valid.
 unfold L.queued in Chain. rewrite Queue /= Tag in Chain. destruct Chain as[Head Rest].
 exact(Logic.eq_trans PC(Logic.eq_sym Head)).
Qed.
Theorem search choices initial whole first current:
 W.segment choices initial whole first current ->quiet choices initial whole first current \/
 exists pivot,quiet choices initial whole first pivot /\W.segment choices initial whole pivot current /\
 (is_zero(Store.acc 46570%num(A.lane_store(P.actual choices pivot)))=false \/C.cancel(A.lane_store(P.actual choices pivot))=true).
Proof.
 move=>Path. induction Path as[current records Run|first before after records Path IH Run Link Eval].
 - left. exact(same choices initial whole current).
 - destruct IH as[Quiet|[pivot[Quiet[Suffix Event]]]].
   + case Cancel:(C.cancel(A.lane_store(P.actual choices before))).
     * right. exists before. split;first exact Quiet. split;last by right.
       exact(W.followed choices initial whole before before after records(W.segment_here choices initial whole before records Run)Run Link Eval).
     * case Input:(is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))).
       -- left. exact(step choices initial whole first before after records Quiet Run Link Eval Input Cancel).
       -- right. exists before. split;first exact Quiet. split;last by left.
          exact(W.followed choices initial whole before before after records(W.segment_here choices initial whole before records Run)Run Link Eval).
   + right. exists pivot. split;first exact Quiet. split;last exact Event.
     exact(W.followed choices initial whole pivot before after records Suffix Run Link Eval).
Qed.
Theorem segment_run choices initial whole first current:
 W.segment choices initial whole first current ->exists records,S.execution choices initial whole current records.
Proof.
 move=>Path. induction Path as[current records Run|first before after records Path IH Run Link Eval].
 - by exists records.
 - eexists. exact(S.next choices initial whole before after records Run Link Eval).
Qed.
Theorem first_input choices reset_sample initial whole first current cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->W.segment choices initial whole first current ->H.history choices initial whole first cache relay q seed pending ->
 M.chain_from anchor(L.queued choices first q++L.pending_sources pending)(Q.pc choices first) ->
 exists pivot cache1 relay1 q1 pending1,
 quiet choices initial whole first pivot /\W.segment choices initial whole pivot current /\
 H.history choices initial whole pivot cache1 relay1 q1 seed pending1 /\
 M.chain_from anchor(L.queued choices pivot q1++L.pending_sources pending1)(Q.pc choices pivot) /\
 (C.cancel(A.lane_store(P.actual choices pivot))=true \/
 (is_zero(Store.acc 46570%num(A.lane_store(P.actual choices pivot)))=false /\Store.acc 46566%num(A.lane_store(P.actual choices pivot))=anchor) \/
 (pivot=current /\is_zero(Store.acc 46570%num(A.lane_store(P.actual choices pivot)))=true /\C.cancel(A.lane_store(P.actual choices pivot))=false)).
Proof.
 move=>Init Domain Path Trace Chain. have Found:=search choices initial whole first current Path.
 destruct Found as[Quiet|[pivot[Quiet[Suffix Event]]]].
 - have[cache1[relay1[q1[pending1[Trace1 Chain1]]]]]:=preserve choices reset_sample initial whole first current anchor Init Domain Quiet cache relay q seed pending Trace Chain.
   have[records Run]:=segment_run _ _ _ _ _ Path.
   exists current,cache1,relay1,q1,pending1.
   split;first exact Quiet. split;first exact(W.segment_here choices initial whole current records Run).
   split;first exact Trace1. split;first exact Chain1.
   case Cancel:(C.cancel(A.lane_store(P.actual choices current)));first by left.
   case Input:(is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current)))).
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
Print Assumptions first_input.
End IMFetchNextInputSpan.
