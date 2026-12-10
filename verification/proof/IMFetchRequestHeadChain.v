From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchRequestChainHistory IMFetchInputRequestHead.
Module IMFetchRequestHeadChain.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module R:=IMFetchRequestChainHistory.IMFetchRequestChainHistory.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module I:=IMFetchInputRequestHead.IMFetchInputRequestHead.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module O:=IMFetchPhysicalRequestOrder.IMFetchPhysicalRequestOrder.
Module Q:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Theorem actual_head_tail choices reset_sample initial whole current cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->H.history choices initial whole current cache relay q seed pending ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current)))=false ->
 exists entry rest id request,
 O.queued choices current q=Some entry::rest /\J.request_tag entry=Some(id,request) /\
 IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.accepted request /\
 M.chain_from(M.request_npc request)(map L.entry_source rest++L.pending_sources pending)(Q.pc choices current).
Proof.
 move=>Init Domain Trace Valid.
 have Flow:=H.physical _ _ _ _ _ _ _ _ _ Trace.
 have[entry[rest[id[request[Queue[Tag[Sorted[Reached[Accepted Other]]]]]]]]]:=I.actual_head choices reset_sample initial whole current cache relay q seed Init Domain Flow Valid.
 have Chain:=R.invariant choices reset_sample initial whole current cache relay q seed pending Init Domain Trace.
 unfold R.coherent,L.queued in Chain. rewrite Queue /= Tag in Chain.
 destruct Chain as[start[Head Tail]].
 exists entry,rest,id,request. split;first exact Queue. split;first exact Tag.
 exact(conj Accepted Tail).
Qed.
Print Assumptions actual_head_tail.
End IMFetchRequestHeadChain.
