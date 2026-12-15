From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchRequestChainHistory IMCFetchInputRequestHead FetchRequestRawTagFields.
Module IMCFetchRequestHeadChainFields.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_head choices reset_sample initial whole current cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache relay q seed pending ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 exists entry rest id request,
 IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices current q=Some entry::rest /\FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry=Some(id,request) /\
 IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted request /\
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=FetchRequestSourceChainMath.FetchRequestSourceChainMath.request_pc request /\
 Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=FetchRequestSourceChainMath.FetchRequestSourceChainMath.request_npc request /\
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from(FetchRequestSourceChainMath.FetchRequestSourceChainMath.request_npc request)(map IMCFetchRequestSourceList.IMCFetchRequestSourceList.entry_source rest++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices current).
Proof.
 move=>Init Domain Trace Valid.
 have Flow:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.physical _ _ _ _ _ _ _ _ _ Trace.
 have[entry[rest[id[request[Queue[Tag[Sorted[Reached[Accepted[PC NPC]]]]]]]]]]:=IMCFetchInputRequestHead.IMCFetchInputRequestHead.actual_head choices reset_sample initial whole current cache relay q seed Init Domain Flow Valid.
 have Chain:=IMCFetchRequestChainHistory.IMCFetchRequestChainHistory.invariant choices reset_sample initial whole current cache relay q seed pending Init Domain Trace.
 unfold IMCFetchRequestChainHistory.IMCFetchRequestChainHistory.coherent,IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued in Chain. rewrite Queue /= Tag in Chain.
 destruct Chain as[start[Head Tail]].
 have ActualPC:Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=FetchRequestSourceChainMath.FetchRequestSourceChainMath.request_pc request.
 { rewrite PC(FetchRequestRawTagFields.FetchRequestRawTagFields.pc id request). reflexivity. }
 have ActualNPC:Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=FetchRequestSourceChainMath.FetchRequestSourceChainMath.request_npc request.
 { rewrite NPC(FetchRequestRawTagFields.FetchRequestRawTagFields.npc id request). reflexivity. }
 exists entry,rest,id,request.
 exact(conj Queue(conj Tag(conj Accepted(conj ActualPC(conj ActualNPC Tail))))).
Qed.
End IMCFetchRequestHeadChainFields.
