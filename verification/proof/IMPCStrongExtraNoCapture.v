From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMIdleWaitingCursor IBFEffectiveSixActualCarry IMPCForceSequentialPrediction IBFExtraNoFireActualStep.
Module IMPCStrongExtraNoCapture.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module W:=IMIdleWaitingCursor.IMIdleWaitingCursor.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor offset:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 J.cursor_realized choices before q pending(J.ExtraCursor anchor offset) ->
 Cancel.cancel(A.lane_store(P.actual choices before))=false ->
 is_zero(Store.acc 47215%num(A.lane_store(P.actual choices before)))=true ->
 exists c1 r1 q1 p1 claim1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 J.cursor_realized choices after q1 p1 claim1 /\low 39(J.next_cf_pc claim1)=low 39(J.next_cf_pc(J.ExtraCursor anchor offset)).
Proof.
 move=>Init Domain Run Trace Link[State[Offset Chain]]Clear NoCapture.
 have[Cache Redirect]:=Cancel.cancel_false _ Clear.
 have Reset:is_zero(Store.acc 1343%num(A.lane_store(P.actual choices before)))=true.
 { by rewrite(FetchResetAliases.FetchResetAliases.shared_reset(P.actual choices before))-(FetchResetAliases.FetchResetAliases.cache_reset_equal(P.actual choices before)). }
 have Flush:is_zero(Store.acc 47254%num(A.lane_store(P.actual choices before)))=true.
 { by rewrite(proj1(proj2(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(P.actual choices before))))Redirect. }
 have[NoFire[Mask IBFReset]]:=CFNoCaptureControlFacts.CFNoCaptureControlFacts.actual_no_capture choices initial whole before records Run Reset Flush NoCapture.
 have Cases:
 (Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2 1 /\
 Store.acc 51292%num(A.lane_store(P.actual choices after))=C.fit(Fuint 3)(Store.acc 51292%num(A.lane_store(P.actual choices before))) /\
 (Store.acc 46570%num(A.lane_store(P.actual choices before))=[::false] \/Store.acc 46318%num(A.lane_store(P.actual choices before))=[::false])) \/
 (exists wait3,Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2(if wait3 then 3 else 2) /\
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(A.lane_store(P.actual choices before))=true /\
 Store.acc 51288%num(A.lane_store(P.actual choices after))=C.fit(Fuint 39)(Store.acc 51299%num(A.lane_store(P.actual choices before)))).
 { destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Known].
   exact(IBFExtraNoFireActualStep.IBFExtraNoFireActualStep.actual_two_views choices _ _ _ _ _ _ _ v0 v1 State NoFire Mask IBFReset). }
 destruct Cases as[[NextState[NextOffset NoPop]]|[wait3[NextState[Overwrite Saved]]]].
 - have NoPop0:is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=true \/Store.acc 46318%num(A.lane_store(P.actual choices before))=[::false].
   { destruct NoPop as[Empty|Ready];[left;by rewrite Empty|by right]. }
   have After:=IMFetchRequestNoPopAnchor.IMFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Clear NoPop0.
   destruct After as(c1&r1&q1&p1&NextTrace&NextChain).
   exists c1,r1,q1,p1,(J.ExtraCursor anchor offset). split;first exact NextTrace. split;last reflexivity.
   split;first exact NextState. split;last exact NextChain.
   by rewrite NextOffset Offset Fit.fit_uint_low (low_low _ (leqnn 3)).
 - have Active:=IBFCarryPCInputValid.IBFCarryPCInputValid.overwrite_requires_input(P.actual choices before)Overwrite.
   have PC:=IMFetchNextInputSpan.IMFetchNextInputSpan.actual_input_pc choices reset_sample initial whole before cache relay q seed pending anchor Init Domain Trace Chain Active.
   have Source:Store.acc 51299%num(A.lane_store(P.actual choices before))=J.next_cf_pc(J.ExtraCursor anchor offset).
   { rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(P.actual choices before)State Mask)PC Offset.
     by rewrite IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.low_three (low_low _ (leqnn 3)). }
   have After:=W.history_next choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link.
   destruct After as(c1&r1&q1&p1&NextTrace).
   have[start NextChain]:=IMFetchRequestChainHistory.IMFetchRequestChainHistory.invariant choices reset_sample initial whole after c1 r1 q1 seed p1 Init Domain NextTrace.
   exists c1,r1,q1,p1,(J.WaitingCursor(J.next_cf_pc(J.ExtraCursor anchor offset))start wait3).
   split;first exact NextTrace. split.
   + split;first exact NextState. split;last exact NextChain.
     by rewrite Saved Source Fit.fit_uint_low (low_low _ (leqnn 39)).
   + exact(low_low _ (leqnn 39)).
Qed.
Print Assumptions actual_step.
End IMPCStrongExtraNoCapture.
