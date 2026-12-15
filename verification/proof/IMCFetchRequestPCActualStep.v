From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchActivePendingStep FetchResetAliases IMCFetchQuietPCSuccessor.
Module IMCFetchRequestPCActualStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem idle_request_pc_hold choices initial whole before after:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices after=IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices before.
Proof.
 move=>Link Cancel NoAccept.
 have[Reset Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_false _ Cancel.
 have PCReset:is_zero(Store.acc 46594%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { by rewrite(FetchResetAliases.FetchResetAliases.pc_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))-(FetchResetAliases.FetchResetAliases.cache_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)). }
 have Update:is_zero(Store.acc 51626%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { case Hot:(is_zero(Store.acc 51626%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));first reflexivity.
   have[Bad|Accepted]:=FetchPNPCUpdateCauses.FetchPNPCUpdateCauses.actual_update_cause(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Hot.
   - by rewrite Redirect in Bad.
   - exfalso. exact(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept_false _ NoAccept Accepted). }
 have Hold:IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices after=IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices before.
 { destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache_record query output v0 v1 Actual Prefix Trace].
   exact(FetchPCResetStallStep.FetchPCResetStallStep.stalled choices _ _ _ _ _ _ _ v0 v1 PCReset Update). }
 exact Hold.
Qed.
Theorem accepted_pc_next choices initial whole before after:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->
 IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices after=FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.npc(Store.acc 192%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
Proof.
 move=>Link Cancel[Valid Ready]. have[Reset Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_false _ Cancel.
 have PCReset:is_zero(Store.acc 46594%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { by rewrite(FetchResetAliases.FetchResetAliases.pc_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))-(FetchResetAliases.FetchResetAliases.cache_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)). }
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 rewrite/IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc(FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.actual_accepted_two_views choices _ _ _ _ _ _ _ v0 v1 Valid Ready)PCReset.
 have Width:=FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.npc_width(Store.acc 192%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
 rewrite -{1}Width. exact(low_size _).
Qed.
End IMCFetchRequestPCActualStep.
