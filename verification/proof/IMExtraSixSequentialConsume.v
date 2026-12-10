From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFExtraSixSequentialReady IBFExtraSixActualCarry IMExtraSixRequestFirstCF IMFetchRequestConsumeAnchor IMFetchRequestHeadChainFields IMWait2RequestAnchorSpan.
Module IMExtraSixSequentialConsume.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module Q:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Module O:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(A.lane_store(P.actual choices before))=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store(P.actual choices before))=from_nat 3 6 ->
 Store.acc 51324%num(A.lane_store(P.actual choices before))=[::false] ->
 Store.acc 46570%num(A.lane_store(P.actual choices before))=[::true] ->
 nth false(Store.acc 46500%num(A.lane_store(P.actual choices before)))3=true ->
 Store.acc 46399%num(A.lane_store(P.actual choices before))=[::false] ->
 Store.acc 46316%num(A.lane_store(P.actual choices before))=[::false] ->
 O.overwrite(A.lane_store(P.actual choices before))=true /\
 Store.acc 51288%num(A.lane_store(P.actual choices after))=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(A.lane_store(P.actual choices before))) /\
 Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2(if nth false(Store.acc 46500%num(A.lane_store(P.actual choices before)))2 then 3 else 2) /\
 exists c1 r1 q1 p1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 M.chain_from(Store.acc 46564%num(A.lane_store(P.actual choices before)))
 (L.queued choices after q1++L.pending_sources p1)(Q.pc choices after) /\
 (forall later,IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.span choices initial whole after later ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices later)))=false ->
 Store.acc 46566%num(A.lane_store(P.actual choices later))=Store.acc 46564%num(A.lane_store(P.actual choices before))).
Proof.
 move=>Init Domain Run Trace Link State Offset Ordinary Input SeqBit Reset Flush.
 have Clear:=IMFetchRequestConsumeAnchor.IMFetchRequestConsumeAnchor.uncanceled(P.actual choices before)Reset Flush.
 have Active:is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=false by rewrite Input.
 have[_[Mask[_ ResetIBF]]]:=IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.hot_controls(P.actual choices before)Active Clear.
 have Ready:=IBFExtraSixSequentialReady.IBFExtraSixSequentialReady.actual_ready(P.actual choices before)State Offset Ordinary Input SeqBit.
 have[Overwrite[Saved Next]]:=IBFExtraSixActualCarry.IBFExtraSixActualCarry.actual_step choices initial whole before after Link State Offset Ordinary Input Mask ResetIBF.
 split;first exact Overwrite. split;first exact Saved. split;first exact Next.
 have Fields:=IMFetchRequestHeadChainFields.IMFetchRequestHeadChainFields.actual_head choices reset_sample initial whole before cache relay q seed pending Init Domain Trace Active.
 destruct Fields as(e0 & t0 & i0 & r0 & Queue0 & Tag0 & Accepted & PC & NPC & Tail).
 have Consumed:=IMFetchRequestConsumeAnchor.IMFetchRequestConsumeAnchor.actual_consumption choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link Active Ready Reset Flush.
 destruct Consumed as(e1 & t1 & i1 & r1 & c1 & relay1 & q1 & p1 & Queue1 & Tag1 & After & Chain).
 rewrite Queue0 in Queue1. injection Queue1 as Equal _ . subst e1.
 rewrite Tag0 in Tag1. injection Tag1 as EqualId EqualRequest. subst i1 r1.
 exists c1,relay1,q1,p1. split;first exact After.
 have Anchored:M.chain_from(Store.acc 46564%num(A.lane_store(P.actual choices before)))
 (L.queued choices after q1++L.pending_sources p1)(Q.pc choices after) by rewrite NPC.
 split;first exact Anchored. move=>later Path Valid.
 exact(IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.actual_input_pc choices reset_sample initial whole after later _ c1 relay1 q1 seed p1 Init Domain Path After Anchored Valid).
Qed.
Print Assumptions actual_step.
End IMExtraSixSequentialConsume.
