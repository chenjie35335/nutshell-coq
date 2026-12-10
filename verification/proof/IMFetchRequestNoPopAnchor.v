From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchPhysicalNoPopStep IMFetchActivePendingHistory IMFetchRequestSourceList IMFetchRequestPCActualStep FetchRequestSourceChainMath.
Module IMFetchRequestNoPopAnchor.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module Q:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Module PC:=IMFetchRequestPCActualStep.IMFetchRequestPCActualStep.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 M.chain_from anchor(L.queued choices before q++L.pending_sources pending)(Q.pc choices before) ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 C.cancel(A.lane_store(P.actual choices before))=false ->
 (is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=true \/Store.acc 46318%num(A.lane_store(P.actual choices before))=[::false]) ->
 exists aftercache afterrelay afterq afterpending,
 H.history choices initial whole after aftercache afterrelay afterq seed afterpending /\
 M.chain_from anchor(L.queued choices after afterq++L.pending_sources afterpending)(Q.pc choices after).
Proof.
 move=>Init Domain Run Trace Chain Link Cancel NoPop.
 have Flow:=H.physical _ _ _ _ _ _ _ _ _ Trace.
 have[Joint _]:=F.facts _ _ _ _ _ _ _ _ Flow.
 have[head[enq[reset[Bound[HeadWord[EnqWord[ResetWord Next]]]]]]]:=IMFetchNonemptyRequestTagsStep.IMFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Init Domain Run Link Joint.
 have Order:=IMFetchPhysicalNoPopStep.IMFetchPhysicalNoPopStep.actual_step choices initial whole before after cache relay q seed head enq reset Flow Link Bound HeadWord EnqWord ResetWord NoPop.
 have AfterTrace:=H.step choices initial whole before after cache relay q seed pending records head enq reset Trace Run Link Bound HeadWord EnqWord ResetWord Next.
 eexists;eexists;eexists;eexists. split;first exact AfterTrace.
 rewrite/L.queued Order Cancel map_cat/C.advance Cancel.
 case EnqTest:(is_zero(Store.acc 48096%num(A.lane_store(P.actual choices before)))).
 - case Accept:(C.accept(A.lane_store(P.actual choices before))).
   + have Accepted:=proj1(C.accept_true _)Accept.
     have Empty:=H.acceptance_has_no_pending choices reset_sample initial whole before records cache relay q seed pending Init Domain Run Trace Accepted.
     rewrite Empty/L.pending_sources cats0 in Chain.
     have PCSource:M.request_pc(A.lane_store(P.actual choices before))=Q.pc choices before by exact(FetchIFUUser.FetchIFUUser.actual_user_pc(P.actual choices before)).
     have Advance:=M.chain_append _ _ _ (P.cycle choices before)(A.lane_store(P.actual choices before))Chain PCSource.
     rewrite(PC.accepted_pc_next choices initial whole before after Link Cancel Accepted) ?cats0. exact Advance.
   + rewrite ?cats0(PC.idle_request_pc_hold choices initial whole before after Link Cancel Accept). exact Chain.
 - have[[id request][Pending Cache]]:=H.response_has_pending choices reset_sample initial whole before records cache relay q seed pending Init Domain Run Trace EnqTest.
   have NoAccept:C.accept(A.lane_store(P.actual choices before))=false.
   { case Ac:(C.accept(A.lane_store(P.actual choices before)));last reflexivity.
     have Empty:=H.acceptance_has_no_pending choices reset_sample initial whole before records cache relay q seed pending Init Domain Run Trace(proj1(C.accept_true _)Ac).
     by rewrite Pending in Empty. }
   rewrite Pending/L.pending_sources in Chain.
   rewrite Cache/L.pending_sources ?cats0(PC.idle_request_pc_hold choices initial whole before after Link Cancel NoAccept).
   exact Chain.
Qed.
Print Assumptions actual_step.
End IMFetchRequestNoPopAnchor.
