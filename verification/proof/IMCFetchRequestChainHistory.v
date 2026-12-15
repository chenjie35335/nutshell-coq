From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchRequestSourceList IMCFetchPendingInitialEmpty IMCFetchRequestPCActualStep FetchRequestSourceChainMath.
Module IMCFetchRequestChainHistory.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Definition coherent choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)q pending:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.connected(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices current q++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices current).
Theorem invariant choices reset_sample initial whole current cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache relay q seed pending ->coherent choices current q pending.
Proof.
 move=>Initialize Domain Trace. induction Trace as[reset_inputs inputs states view Init Eval|before after cache relay q seed pending records head enq reset Past IH Run Link Bound Head EnqueueWord Reset Next].
 - rewrite/coherent/IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued(IMCFetchPendingInitialEmpty.IMCFetchPendingInitialEmpty.actual_empty choices reset_inputs initial inputs states view Init).
   exact(FetchRequestSourceChainMath.FetchRequestSourceChainMath.connected_nil _).
 - have Flow:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.physical _ _ _ _ _ _ _ _ _ Past.
   have[dequeue Order]:=IMCFetchRequestSourceList.IMCFetchRequestSourceList.actual_step choices initial whole before after cache relay q seed head enq reset Flow Link Bound Head EnqueueWord Reset.
   unfold coherent in IH|-*. rewrite Order/IMCFetchActivePendingStep.IMCFetchActivePendingStep.advance.
   case Cancel:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
   + exact(FetchRequestSourceChainMath.FetchRequestSourceChainMath.connected_nil _).
   + case Enq:(is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))).
     * case Accept:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
       -- have Accepted:=proj1(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept_true _)Accept.
          have Empty:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.acceptance_has_no_pending choices reset_sample initial whole before records cache relay q seed pending Initialize Domain Run Past Accepted.
          rewrite Empty/IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources cats0 in IH.
          have Dropped:FetchRequestSourceChainMath.FetchRequestSourceChainMath.connected(if dequeue then behead(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices before q)else IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices before q)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices before).
          { destruct dequeue;last exact IH.
            have Pop:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.connected_pop_prefix(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices before q)[::](IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices before).
            rewrite !cats0 in Pop. exact(Pop IH). }
          have PCSource:FetchRequestSourceChainMath.FetchRequestSourceChainMath.request_pc(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices before.
          { exact(FetchIFUUser.FetchIFUUser.actual_user_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)). }
          have Appended:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.connected_append _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))Dropped PCSource.
          rewrite(IMCFetchRequestPCActualStep.IMCFetchRequestPCActualStep.accepted_pc_next choices initial whole before after Link Cancel Accepted).
          rewrite ?cats0. exact Appended.
       -- rewrite ?cats0. have Hold:=IMCFetchRequestPCActualStep.IMCFetchRequestPCActualStep.idle_request_pc_hold choices initial whole before after Link Cancel Accept.
          rewrite -Hold in IH.
          destruct dequeue;last exact IH.
          exact(FetchRequestSourceChainMath.FetchRequestSourceChainMath.connected_pop_prefix _ _ _ IH).
     * have[[id request][Pending Cache]]:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.response_has_pending choices reset_sample initial whole before records cache relay q seed pending Initialize Domain Run Past Enq.
       have NoAccept:IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false.
       { case Ac:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)));last reflexivity.
         have Accepted:=proj1(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept_true _)Ac.
         have Empty:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.acceptance_has_no_pending choices reset_sample initial whole before records cache relay q seed pending Initialize Domain Run Past Accepted.
         by rewrite Pending in Empty. }
       rewrite Pending/IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources in IH.
       rewrite Cache/IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources ?cats0.
       have Hold:=IMCFetchRequestPCActualStep.IMCFetchRequestPCActualStep.idle_request_pc_hold choices initial whole before after Link Cancel NoAccept.
       rewrite -Hold in IH.
       destruct dequeue;last exact IH.
       exact(FetchRequestSourceChainMath.FetchRequestSourceChainMath.connected_pop_prefix _ _ _ IH).
Qed.
Theorem actual_prefix choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists cache relay q seed pending,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache relay q seed pending /\coherent choices current q pending.
Proof.
 move=>Init Domain Run.
 have[cache[relay[q[seed[pending Trace]]]]]:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.actual_prefix choices reset_sample initial whole current records Init Domain Run.
 exists cache,relay,q,seed,pending. split;first exact Trace.
 exact(invariant choices reset_sample initial whole current cache relay q seed pending Init Domain Trace).
Qed.
End IMCFetchRequestChainHistory.
