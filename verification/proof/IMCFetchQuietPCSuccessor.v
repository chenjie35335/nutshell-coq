From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMCCacheFirstAcceptedInterval FetchPNPCUpdateCauses FetchPCResetStallStep FetchAcceptedPNPCSuccessor.
Module IMCFetchQuietPCSuccessor.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Definition pc choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=low 39(Store.acc 51583%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))).
Definition recovery(store:Store.t):Prop:=
 is_zero(Store.acc 46594%num store)=false \/is_zero(Store.acc 46584%num store)=false.
(* A finite actual interval with no newly accepted request either preserves
   the PC register, or contains a real reset/redirect edge. This conclusion
   concerns the input controls, not an assumed endpoint PC equality. *)
Theorem quiet_pc_or_recovery choices initial whole first current:
 IMCCacheFirstAcceptedInterval.IMCCacheFirstAcceptedInterval.quiet choices initial whole first current ->
 pc choices current=pc choices first \/
 exists edge successor records,
 IMCCacheFirstAcceptedInterval.IMCCacheFirstAcceptedInterval.quiet choices initial whole first edge /\
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole edge records /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole edge successor /\
 IMCCacheFirstAcceptedInterval.IMCCacheFirstAcceptedInterval.quiet choices initial whole successor current /\
 recovery(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices edge)).
Proof.
 move=>Quiet. induction Quiet as[current|first before after records Quiet IH Execution Link Unaccepted].
 - by left.
 - destruct IH as[Same|[edge[successor[oldrecords[Prefix[Past[OldLink[Suffix Cause]]]]]]]].
   + case Reset:(is_zero(Store.acc 46594%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));last first.
     { right. exists before,after,records. split;first exact Quiet. split;first exact Execution.
       split;first exact Link. split;first exact(IMCCacheFirstAcceptedInterval.IMCCacheFirstAcceptedInterval.same choices initial whole after). by left. }
     case Redirect:(is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));last first.
     { right. exists before,after,records. split;first exact Quiet. split;first exact Execution.
       split;first exact Link. split;first exact(IMCCacheFirstAcceptedInterval.IMCCacheFirstAcceptedInterval.same choices initial whole after). by right. }
     have Update:is_zero(Store.acc 51626%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
     { case E:(is_zero(Store.acc 51626%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));first reflexivity.
       have[Bad|Accepted]:=FetchPNPCUpdateCauses.FetchPNPCUpdateCauses.actual_update_cause(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)E.
       - rewrite Redirect in Bad. discriminate Bad.
       - exfalso. exact(Unaccepted Accepted). }
     left. rewrite /pc.
     have Hold:low 39(Store.acc 51583%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=
       low 39(Store.acc 51583%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
     { destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
       exact(FetchPCResetStallStep.FetchPCResetStallStep.stalled choices _ _ _ _ _ _ _ v0 v1 Reset Update). }
     exact(Logic.eq_trans Hold Same).
   + right. exists edge,successor,oldrecords.
     split;first exact Prefix. split;first exact Past. split;first exact OldLink.
     split;last exact Cause. exact(IMCCacheFirstAcceptedInterval.IMCCacheFirstAcceptedInterval.step choices initial whole successor before after records Suffix Execution Link Unaccepted).
Qed.
Theorem accepted_successor_or_recovery choices initial whole request next current:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole request next ->
 IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices request)) ->
 IMCCacheFirstAcceptedInterval.IMCCacheFirstAcceptedInterval.quiet choices initial whole next current ->
 recovery(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices request)) \/
 pc choices current=FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.npc(Store.acc 192%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices request))) \/
 exists edge successor records,
 IMCCacheFirstAcceptedInterval.IMCCacheFirstAcceptedInterval.quiet choices initial whole next edge /\LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole edge records /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole edge successor /\
 IMCCacheFirstAcceptedInterval.IMCCacheFirstAcceptedInterval.quiet choices initial whole successor current /\recovery(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices edge)).
Proof.
 move=>Link[Valid Ready]Quiet.
 case Reset:(is_zero(Store.acc 46594%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices request))));last by left;left.
 have Advance:pc choices next=FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.npc(Store.acc 192%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices request))).
 { destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
   rewrite /pc(FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.actual_accepted_two_views choices _ _ _ _ _ _ _ v0 v1 Valid Ready)Reset.
   have Width:=FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.npc_width(Store.acc 192%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
   rewrite -{1}Width. exact(low_size _). }
 right. destruct(quiet_pc_or_recovery _ _ _ _ _ Quiet)as[Same|Cause].
 - left. exact(Logic.eq_trans Same Advance).
 - right. exact Cause.
Qed.
End IMCFetchQuietPCSuccessor.
