From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchPhysicalNoPopStep IMCFetchActivePendingHistory IMCFetchRequestSourceList IMCFetchRequestPCActualStep FetchRequestSourceChainMath.
Module IMCFetchRequestNoPopAnchor.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices before q++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices before) ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->
 (is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true \/Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false]) ->
 exists aftercache afterrelay afterq afterpending,
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after aftercache afterrelay afterq seed afterpending /\
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices after afterq++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources afterpending)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices after).
Proof.
 move=>Init Domain Run Trace Chain Link Cancel NoPop.
 have Flow:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.physical _ _ _ _ _ _ _ _ _ Trace.
 have[Joint _]:=IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.facts _ _ _ _ _ _ _ _ Flow.
 have[head[enq[reset[Bound[HeadWord[EnqWord[ResetWord Next]]]]]]]:=IMCFetchNonemptyRequestTagsStep.IMCFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Init Domain Run Link Joint.
 have Order:=IMCFetchPhysicalNoPopStep.IMCFetchPhysicalNoPopStep.actual_step choices initial whole before after cache relay q seed head enq reset Flow Link Bound HeadWord EnqWord ResetWord NoPop.
 have AfterTrace:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.step choices initial whole before after cache relay q seed pending records head enq reset Trace Run Link Bound HeadWord EnqWord ResetWord Next.
 eexists;eexists;eexists;eexists. split;first exact AfterTrace.
 rewrite/IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued Order Cancel map_cat/IMCFetchActivePendingStep.IMCFetchActivePendingStep.advance Cancel.
 case EnqTest:(is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))).
 - case Accept:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
   + have Accepted:=proj1(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept_true _)Accept.
     have Empty:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.acceptance_has_no_pending choices reset_sample initial whole before records cache relay q seed pending Init Domain Run Trace Accepted.
     rewrite Empty/IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources cats0 in Chain.
     have PCSource:FetchRequestSourceChainMath.FetchRequestSourceChainMath.request_pc(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices before by exact(FetchIFUUser.FetchIFUUser.actual_user_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
     have Advance:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_append _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))Chain PCSource.
     rewrite(IMCFetchRequestPCActualStep.IMCFetchRequestPCActualStep.accepted_pc_next choices initial whole before after Link Cancel Accepted) ?cats0. exact Advance.
   + rewrite ?cats0(IMCFetchRequestPCActualStep.IMCFetchRequestPCActualStep.idle_request_pc_hold choices initial whole before after Link Cancel Accept). exact Chain.
 - have[[id request][Pending Cache]]:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.response_has_pending choices reset_sample initial whole before records cache relay q seed pending Init Domain Run Trace EnqTest.
   have NoAccept:IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false.
   { case Ac:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)));last reflexivity.
     have Empty:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.acceptance_has_no_pending choices reset_sample initial whole before records cache relay q seed pending Init Domain Run Trace(proj1(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept_true _)Ac).
     by rewrite Pending in Empty. }
   rewrite Pending/IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources in Chain.
   rewrite Cache/IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources ?cats0(IMCFetchRequestPCActualStep.IMCFetchRequestPCActualStep.idle_request_pc_hold choices initial whole before after Link Cancel NoAccept).
   exact Chain.
Qed.
End IMCFetchRequestNoPopAnchor.
