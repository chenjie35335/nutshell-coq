From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchRequestSourceList IMFetchPendingInitialEmpty IMFetchRequestPCActualStep FetchRequestSourceChainMath.
Module IMFetchRequestChainHistory.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module Q:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module PC:=IMFetchRequestPCActualStep.IMFetchRequestPCActualStep.
Definition coherent choices(current:P.point choices)q pending:=M.connected(L.queued choices current q++L.pending_sources pending)(Q.pc choices current).
Theorem invariant choices reset_sample initial whole current cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->H.history choices initial whole current cache relay q seed pending ->coherent choices current q pending.
Proof.
 move=>Initialize Domain Trace. induction Trace as[reset_inputs inputs states view Init Eval|before after cache relay q seed pending records head enq reset Past IH Run Link Bound Head EnqueueWord Reset Next].
 - rewrite/coherent/L.queued(IMFetchPendingInitialEmpty.IMFetchPendingInitialEmpty.actual_empty choices reset_inputs initial inputs states view Init).
   exact(M.connected_nil _).
 - have Flow:=H.physical _ _ _ _ _ _ _ _ _ Past.
   have[dequeue Order]:=L.actual_step choices initial whole before after cache relay q seed head enq reset Flow Link Bound Head EnqueueWord Reset.
   unfold coherent in IH|-*. rewrite Order/C.advance.
   case Cancel:(C.cancel(A.lane_store(P.actual choices before))).
   + exact(M.connected_nil _).
   + case Enq:(is_zero(Store.acc 48096%num(A.lane_store(P.actual choices before)))).
     * case Accept:(C.accept(A.lane_store(P.actual choices before))).
       -- have Accepted:=proj1(C.accept_true _)Accept.
          have Empty:=H.acceptance_has_no_pending choices reset_sample initial whole before records cache relay q seed pending Initialize Domain Run Past Accepted.
          rewrite Empty/L.pending_sources cats0 in IH.
          have Dropped:M.connected(if dequeue then behead(L.queued choices before q)else L.queued choices before q)(Q.pc choices before).
          { destruct dequeue;last exact IH.
            have Pop:=M.connected_pop_prefix(L.queued choices before q)[::](Q.pc choices before).
            rewrite !cats0 in Pop. exact(Pop IH). }
          have PCSource:M.request_pc(A.lane_store(P.actual choices before))=Q.pc choices before.
          { exact(FetchIFUUser.FetchIFUUser.actual_user_pc(P.actual choices before)). }
          have Appended:=M.connected_append _ _ (P.cycle choices before)(A.lane_store(P.actual choices before))Dropped PCSource.
          rewrite(PC.accepted_pc_next choices initial whole before after Link Cancel Accepted).
          rewrite ?cats0. exact Appended.
       -- rewrite ?cats0. have Hold:=PC.idle_request_pc_hold choices initial whole before after Link Cancel Accept.
          rewrite -Hold in IH.
          destruct dequeue;last exact IH.
          exact(M.connected_pop_prefix _ _ _ IH).
     * have[[id request][Pending Cache]]:=H.response_has_pending choices reset_sample initial whole before records cache relay q seed pending Initialize Domain Run Past Enq.
       have NoAccept:C.accept(A.lane_store(P.actual choices before))=false.
       { case Ac:(C.accept(A.lane_store(P.actual choices before)));last reflexivity.
         have Accepted:=proj1(C.accept_true _)Ac.
         have Empty:=H.acceptance_has_no_pending choices reset_sample initial whole before records cache relay q seed pending Initialize Domain Run Past Accepted.
         by rewrite Pending in Empty. }
       rewrite Pending/L.pending_sources in IH.
       rewrite Cache/L.pending_sources ?cats0.
       have Hold:=PC.idle_request_pc_hold choices initial whole before after Link Cancel NoAccept.
       rewrite -Hold in IH.
       destruct dequeue;last exact IH.
       exact(M.connected_pop_prefix _ _ _ IH).
Qed.
Theorem actual_prefix choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists cache relay q seed pending,H.history choices initial whole current cache relay q seed pending /\coherent choices current q pending.
Proof.
 move=>Init Domain Run.
 have[cache[relay[q[seed[pending Trace]]]]]:=H.actual_prefix choices reset_sample initial whole current records Init Domain Run.
 exists cache,relay,q,seed,pending. split;first exact Trace.
 exact(invariant choices reset_sample initial whole current cache relay q seed pending Init Domain Trace).
Qed.
Print Assumptions invariant.
Print Assumptions actual_prefix.
End IMFetchRequestChainHistory.
