From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMIdleWaitingCursor IBFEffectiveSixActualCarry IMPCForceSequentialPrediction IMPCStrongNoCaptureStep IBFExtraNoFireActualStep.
Module IMPCPlainCursorNoCapture.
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
Definition plain_cursor(claim:J.cursor_claim):Prop:=match claim with J.OddBlocked _ _=>False|_=>True end.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Theorem realized_plain choices reset_sample initial whole current cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->H.history choices initial whole current cache relay q seed pending ->
 W.mode choices current q pending anchor ->exists claim,J.cursor_realized choices current q pending claim /\J.next_cf_pc claim=low 39 anchor /\ plain_cursor claim.
Proof.
 move=>Init Domain Trace Mode.
 destruct Mode as[[State Chain]|[Waiting Value]].
 - exists(J.AwaitInput anchor). split;last (split;[reflexivity|exact I]). exact(conj State Chain).
 - have[start Chain]:=IMFetchRequestChainHistory.IMFetchRequestChainHistory.invariant choices reset_sample initial whole current cache relay q seed pending Init Domain Trace.
   destruct Waiting as[State|State].
   + exists(J.WaitingCursor anchor start false). split;last (split;[reflexivity|exact I]).
     split;first exact State. split;last exact Chain. by rewrite !Fit.fit_uint_low in Value.
   + exists(J.WaitingCursor anchor start true). split;last (split;[reflexivity|exact I]).
     split;first exact State. split;last exact Chain. by rewrite !Fit.fit_uint_low in Value.
Qed.
Definition idle_or_waiting(claim:J.cursor_claim):Prop:=match claim with J.AwaitInput _|J.WaitingCursor _ _ _=>True|_=>False end.
Definition mode_anchor(claim:J.cursor_claim):bits:=match claim with J.AwaitInput anchor=>anchor|J.WaitingCursor saved _ _=>saved|_=>[::]end.
Theorem actual_idle_waiting choices reset_sample initial whole before after records cache relay q seed pending claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 idle_or_waiting claim ->J.cursor_realized choices before q pending claim ->
 Cancel.cancel(A.lane_store(P.actual choices before))=false ->
 is_zero(Store.acc 47215%num(A.lane_store(P.actual choices before)))=true ->
 exists c1 r1 q1 p1 claim1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 J.cursor_realized choices after q1 p1 claim1 /\low 39(J.next_cf_pc claim1)=low 39(J.next_cf_pc claim) /\plain_cursor claim1.
Proof.
 move=>Init Domain Run Trace Link Kind Realized Clear NoCapture.
 have[Cache Redirect]:=Cancel.cancel_false _ Clear.
 have Reset:is_zero(Store.acc 1343%num(A.lane_store(P.actual choices before)))=true.
 { by rewrite(FetchResetAliases.FetchResetAliases.shared_reset(P.actual choices before))-(FetchResetAliases.FetchResetAliases.cache_reset_equal(P.actual choices before)). }
 have Flush:is_zero(Store.acc 47254%num(A.lane_store(P.actual choices before)))=true.
 { by rewrite(proj1(proj2(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(P.actual choices before))))Redirect. }
 have Mode:W.mode choices before q pending(mode_anchor claim).
 { destruct claim as[anchor|anchor offset|saved anchor jump|arch raw];try contradiction.
   - left. exact Realized.
   - right. destruct Realized as[State[Saved Chain]]. split.
     + destruct jump;[right|left];exact State.
     + by rewrite !Fit.fit_uint_low. }
 have Next:=W.actual_no_capture_step choices reset_sample initial whole before after records cache relay q seed pending(mode_anchor claim)Init Domain Run Trace Link Mode Reset Flush NoCapture.
 destruct Next as(c1&r1&q1&p1&NextTrace&NextMode).
 have[claim1[Actual[PC Plain]]]:=realized_plain choices reset_sample initial whole after c1 r1 q1 seed p1(mode_anchor claim)Init Domain NextTrace NextMode.
 exists c1,r1,q1,p1,claim1. split;first exact NextTrace. split;first exact Actual. split;last exact Plain. rewrite PC (low_low _ (leqnn 39)). destruct claim;try contradiction;by rewrite /J.next_cf_pc /mode_anchor (low_low _ (leqnn 39)).
Qed.
Theorem actual_extra choices reset_sample initial whole before after records cache relay q seed pending anchor offset:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 J.cursor_realized choices before q pending(J.ExtraCursor anchor offset) ->
 Cancel.cancel(A.lane_store(P.actual choices before))=false ->
 is_zero(Store.acc 47215%num(A.lane_store(P.actual choices before)))=true ->
 exists c1 r1 q1 p1 claim1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 J.cursor_realized choices after q1 p1 claim1 /\low 39(J.next_cf_pc claim1)=low 39(J.next_cf_pc(J.ExtraCursor anchor offset)) /\plain_cursor claim1.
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
   exists c1,r1,q1,p1,(J.ExtraCursor anchor offset). split;first exact NextTrace. split;last (split;[reflexivity|exact I]).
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
   + split;[exact(low_low _ (leqnn 39))|exact I].
Qed.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 plain_cursor claim ->J.cursor_realized choices before q pending claim ->
 Cancel.cancel(A.lane_store(P.actual choices before))=false ->
 is_zero(Store.acc 47215%num(A.lane_store(P.actual choices before)))=true ->
 exists c1 r1 q1 p1 claim1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 J.cursor_realized choices after q1 p1 claim1 /\J.next_cf_pc claim1=J.next_cf_pc claim /\plain_cursor claim1.
Proof.
 move=>Init Domain Run Trace Link Plain Realized Clear NoCapture.
 have Cases:exists c1 r1 q1 p1 claim1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 J.cursor_realized choices after q1 p1 claim1 /\low 39(J.next_cf_pc claim1)=low 39(J.next_cf_pc claim) /\plain_cursor claim1.
 { destruct claim as[anchor|anchor offset|saved anchor jump|arch raw].
   - exact(actual_idle_waiting choices reset_sample initial whole before after records cache relay q seed pending(J.AwaitInput anchor)Init Domain Run Trace Link I Realized Clear NoCapture).
   - exact(actual_extra choices reset_sample initial whole before after records cache relay q seed pending anchor offset Init Domain Run Trace Link Realized Clear NoCapture).
   - exact(actual_idle_waiting choices reset_sample initial whole before after records cache relay q seed pending(J.WaitingCursor saved anchor jump)Init Domain Run Trace Link I Realized Clear NoCapture).
   - contradiction. }
 destruct Cases as(c1&r1&q1&p1&claim1&NextTrace&NextCursor&PC&NextPlain).
 exists c1,r1,q1,p1,claim1. split;first exact NextTrace. split;first exact NextCursor. split;last exact NextPlain.
 by rewrite !IMPCStrongNoCaptureStep.IMPCStrongNoCaptureStep.low_next_cf in PC.
Qed.
Print Assumptions actual_step.
End IMPCPlainCursorNoCapture.
