From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMIdleWaitingCursor IBFEffectiveSixActualCarry IMPCForceSequentialPrediction.
Module IMPCStrongNoCaptureCases.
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
 J.cursor_realized choices after q1 p1 claim1 /\low 39(J.next_cf_pc claim1)=low 39(J.next_cf_pc claim).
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
 have[claim1[Actual PC]]:=W.realized choices reset_sample initial whole after c1 r1 q1 seed p1(mode_anchor claim)Init Domain NextTrace NextMode.
 exists c1,r1,q1,p1,claim1. split;first exact NextTrace. split;first exact Actual. rewrite PC (low_low _ (leqnn 39)). destruct claim;try contradiction;by rewrite /J.next_cf_pc /mode_anchor (low_low _ (leqnn 39)).
Qed.
Print Assumptions actual_idle_waiting.
End IMPCStrongNoCaptureCases.
