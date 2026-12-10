From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCStrongNoCaptureCases IMPCStrongExtraNoCapture IMIdleOddHeadEpoch.
Module IMPCStrongNoCaptureStep.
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
Lemma low_next_cf claim:low 39(J.next_cf_pc claim)=J.next_cf_pc claim.
Proof.
 destruct claim as[anchor|anchor offset|saved anchor jump|arch raw];cbn[J.next_cf_pc];try exact(low_low _ (leqnn 39)).
 have Width:size(cat(low 3 offset)(extract 38 3 anchor))=39 by rewrite size_cat size_low size_extract.
 by rewrite -{1}Width low_size.
Qed.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 J.cursor_realized choices before q pending claim ->
 Cancel.cancel(A.lane_store(P.actual choices before))=false ->
 is_zero(Store.acc 47215%num(A.lane_store(P.actual choices before)))=true ->
 exists c1 r1 q1 p1 claim1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 J.cursor_realized choices after q1 p1 claim1 /\J.next_cf_pc claim1=J.next_cf_pc claim.
Proof.
 move=>Init Domain Run Trace Link Realized Clear NoCapture.
 have Cases:exists c1 r1 q1 p1 claim1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 J.cursor_realized choices after q1 p1 claim1 /\low 39(J.next_cf_pc claim1)=low 39(J.next_cf_pc claim).
 { destruct claim as[anchor|anchor offset|saved anchor jump|arch raw].
   - exact(IMPCStrongNoCaptureCases.IMPCStrongNoCaptureCases.actual_idle_waiting choices reset_sample initial whole before after records cache relay q seed pending(J.AwaitInput anchor)Init Domain Run Trace Link I Realized Clear NoCapture).
   - exact(IMPCStrongExtraNoCapture.IMPCStrongExtraNoCapture.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor offset Init Domain Run Trace Link Realized Clear NoCapture).
   - exact(IMPCStrongNoCaptureCases.IMPCStrongNoCaptureCases.actual_idle_waiting choices reset_sample initial whole before after records cache relay q seed pending(J.WaitingCursor saved anchor jump)Init Domain Run Trace Link I Realized Clear NoCapture).
   - destruct Realized as[State[Input[Odd Raw]]].
     have After:=IMIdleOddHeadEpoch.IMIdleOddHeadEpoch.actual_step choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link State Odd Input Clear.
     destruct After as(c1&r1&q1&p1&NextTrace&NextState&NextInput&SamePC&NoCF).
     exists c1,r1,q1,p1,(J.OddBlocked arch raw). split;first exact NextTrace. split;last reflexivity.
     split;first exact NextState. split;first exact NextInput.
     exact(conj (Logic.eq_trans(f_equal lsb SamePC)Odd)(Logic.eq_trans(f_equal(low 39)SamePC)Raw)). }
 destruct Cases as(c1&r1&q1&p1&claim1&NextTrace&NextCursor&PC).
 exists c1,r1,q1,p1,claim1. split;first exact NextTrace. split;first exact NextCursor.
 by rewrite !low_next_cf in PC.
Qed.
Print Assumptions actual_step.
End IMPCStrongNoCaptureStep.
