From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchActivePendingStep FetchResetAliases IMFetchQuietPCSuccessor.
Module IMFetchRequestPCActualStep.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module R:=FetchResetAliases.FetchResetAliases.
Module Q:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Module N:=FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.
Theorem idle_request_pc_hold choices initial whole before after:
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 C.cancel(A.lane_store(P.actual choices before))=false ->
 C.accept(A.lane_store(P.actual choices before))=false ->Q.pc choices after=Q.pc choices before.
Proof.
 move=>Link Cancel NoAccept.
 have[Reset Redirect]:=C.cancel_false _ Cancel.
 have PCReset:is_zero(Store.acc 46594%num(A.lane_store(P.actual choices before)))=true.
 { by rewrite(R.pc_reset_equal(P.actual choices before))-(R.cache_reset_equal(P.actual choices before)). }
 have Update:is_zero(Store.acc 51626%num(A.lane_store(P.actual choices before)))=true.
 { case Hot:(is_zero(Store.acc 51626%num(A.lane_store(P.actual choices before))));first reflexivity.
   have[Bad|Accepted]:=FetchPNPCUpdateCauses.FetchPNPCUpdateCauses.actual_update_cause(P.actual choices before)Hot.
   - by rewrite Redirect in Bad.
   - exfalso. exact(C.accept_false _ NoAccept Accepted). }
 have Hold:Q.pc choices after=Q.pc choices before.
 { destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache_record query output v0 v1 Actual Prefix Trace].
   exact(FetchPCResetStallStep.FetchPCResetStallStep.stalled choices _ _ _ _ _ _ _ v0 v1 PCReset Update). }
 exact Hold.
Qed.
Theorem accepted_pc_next choices initial whole before after:
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 C.cancel(A.lane_store(P.actual choices before))=false ->
 IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.accepted(A.lane_store(P.actual choices before)) ->
 Q.pc choices after=N.npc(Store.acc 192%num(A.lane_store(P.actual choices before))).
Proof.
 move=>Link Cancel[Valid Ready]. have[Reset Redirect]:=C.cancel_false _ Cancel.
 have PCReset:is_zero(Store.acc 46594%num(A.lane_store(P.actual choices before)))=true.
 { by rewrite(R.pc_reset_equal(P.actual choices before))-(R.cache_reset_equal(P.actual choices before)). }
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 rewrite/Q.pc(N.actual_accepted_two_views choices _ _ _ _ _ _ _ v0 v1 Valid Ready)PCReset.
 have Width:=FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.npc_width(Store.acc 192%num(A.lane_store v0)).
 rewrite -{1}Width. exact(low_size _).
Qed.
Print Assumptions idle_request_pc_hold.
Print Assumptions accepted_pc_next.
End IMFetchRequestPCActualStep.
