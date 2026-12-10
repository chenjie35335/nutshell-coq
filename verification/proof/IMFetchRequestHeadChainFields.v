From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchRequestChainHistory IMFetchInputRequestHead FetchRequestRawTagFields.
Module IMFetchRequestHeadChainFields.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module R:=IMFetchRequestChainHistory.IMFetchRequestChainHistory.
Module I:=IMFetchInputRequestHead.IMFetchInputRequestHead.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module O:=IMFetchPhysicalRequestOrder.IMFetchPhysicalRequestOrder.
Module Q:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Module Raw:=FetchRequestRawTagFields.FetchRequestRawTagFields.
Theorem actual_head choices reset_sample initial whole current cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->H.history choices initial whole current cache relay q seed pending ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current)))=false ->
 exists entry rest id request,
 O.queued choices current q=Some entry::rest /\J.request_tag entry=Some(id,request) /\
 IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.accepted request /\
 Store.acc 46566%num(A.lane_store(P.actual choices current))=M.request_pc request /\
 Store.acc 46564%num(A.lane_store(P.actual choices current))=M.request_npc request /\
 M.chain_from(M.request_npc request)(map L.entry_source rest++L.pending_sources pending)(Q.pc choices current).
Proof.
 move=>Init Domain Trace Valid.
 have Flow:=H.physical _ _ _ _ _ _ _ _ _ Trace.
 have[entry[rest[id[request[Queue[Tag[Sorted[Reached[Accepted[PC NPC]]]]]]]]]]:=I.actual_head choices reset_sample initial whole current cache relay q seed Init Domain Flow Valid.
 have Chain:=R.invariant choices reset_sample initial whole current cache relay q seed pending Init Domain Trace.
 unfold R.coherent,L.queued in Chain. rewrite Queue /= Tag in Chain.
 destruct Chain as[start[Head Tail]].
 have ActualPC:Store.acc 46566%num(A.lane_store(P.actual choices current))=M.request_pc request.
 { rewrite PC(Raw.pc id request). reflexivity. }
 have ActualNPC:Store.acc 46564%num(A.lane_store(P.actual choices current))=M.request_npc request.
 { rewrite NPC(Raw.npc id request). reflexivity. }
 exists entry,rest,id,request.
 exact(conj Queue(conj Tag(conj Accepted(conj ActualPC(conj ActualNPC Tail))))).
Qed.
Print Assumptions actual_head.
End IMFetchRequestHeadChainFields.
