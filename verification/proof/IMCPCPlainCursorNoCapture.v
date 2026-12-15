From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualRegisterLane CFNoCaptureControlFacts EXMemoryReportExecutionAncestor FetchRedirectCancellation FetchResetAliases FrontendIMCLegalInstructionDomain IBFCarryPCInputValid IBFCarryPCOwnerHistory IBFExtraNoFireActualStep IBFExtraWaitingPCSources IBFIdleRetainedNoForcePCStep IMCFetchActivePendingHistory IMCFetchActivePendingStep IMCFetchNextInputSpan IMCFetchRequestChainHistory IMCFetchRequestNoPopAnchor IMCIdleWaitingCursor IMCPCJointInvariantDraft LoadSynchronizedReceiptExecution MemoryQueueControlEdge ParameterizedRFTransitionCone.

Module IMCPCPlainCursorNoCapture.
Definition plain_cursor(claim:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_claim):Prop:=match claim with IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.OddBlocked _ _=>False|_=>True end.
Theorem realized_plain choices reset_sample initial whole current cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache relay q seed pending ->
 IMCIdleWaitingCursor.IMCIdleWaitingCursor.mode choices current q pending anchor ->exists claim,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices current q pending claim /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim=low 39 anchor /\ plain_cursor claim.
Proof.
 move=>Init Domain Trace Mode.
 destruct Mode as[[State Chain]|[Waiting Value]].
 - exists(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor). split;last (split;[reflexivity|exact I]). exact(conj State Chain).
 - have[start Chain]:=IMCFetchRequestChainHistory.IMCFetchRequestChainHistory.invariant choices reset_sample initial whole current cache relay q seed pending Init Domain Trace.
   destruct Waiting as[State|State].
   + exists(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.WaitingCursor anchor start false). split;last (split;[reflexivity|exact I]).
     split;first exact State. split;last exact Chain. by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Value.
   + exists(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.WaitingCursor anchor start true). split;last (split;[reflexivity|exact I]).
     split;first exact State. split;last exact Chain. by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Value.
Qed.
Definition idle_or_waiting(claim:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_claim):Prop:=match claim with IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput _|IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.WaitingCursor _ _ _=>True|_=>False end.
Definition mode_anchor(claim:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_claim):bits:=match claim with IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor=>anchor|IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.WaitingCursor saved _ _=>saved|_=>[::]end.
Theorem actual_idle_waiting choices reset_sample initial whole before after records cache relay q seed pending claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 idle_or_waiting claim ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices before q pending claim ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->
 is_zero(Store.acc 47215%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 exists c1 r1 q1 p1 claim1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after c1 r1 q1 seed p1 /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q1 p1 claim1 /\low 39(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)=low 39(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim) /\plain_cursor claim1.
Proof.
 move=>Init Domain Run Trace Link Kind Realized Clear NoCapture.
 have[Cache Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_false _ Clear.
 have Reset:is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { by rewrite(FetchResetAliases.FetchResetAliases.shared_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))-(FetchResetAliases.FetchResetAliases.cache_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)). }
 have Flush:is_zero(Store.acc 47254%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { by rewrite(proj1(proj2(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))Redirect. }
 have Mode:IMCIdleWaitingCursor.IMCIdleWaitingCursor.mode choices before q pending(mode_anchor claim).
 { destruct claim as[anchor|anchor offset|saved anchor jump|arch raw];try contradiction.
   - left. exact Realized.
   - right. destruct Realized as[State[Saved Chain]]. split.
     + destruct jump;[right|left];exact State.
     + by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. }
 have Next:=IMCIdleWaitingCursor.IMCIdleWaitingCursor.actual_no_capture_step choices reset_sample initial whole before after records cache relay q seed pending(mode_anchor claim)Init Domain Run Trace Link Mode Reset Flush NoCapture.
 destruct Next as(c1&r1&q1&p1&NextTrace&NextMode).
 have[claim1[Actual[PC Plain]]]:=realized_plain choices reset_sample initial whole after c1 r1 q1 seed p1(mode_anchor claim)Init Domain NextTrace NextMode.
 exists c1,r1,q1,p1,claim1. split;first exact NextTrace. split;first exact Actual. split;last exact Plain. rewrite PC (low_low _ (leqnn 39)). destruct claim;try contradiction;by rewrite /IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc /mode_anchor (low_low _ (leqnn 39)).
Qed.
Theorem actual_extra choices reset_sample initial whole before after records cache relay q seed pending anchor offset:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices before q pending(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ExtraCursor anchor offset) ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->
 is_zero(Store.acc 47215%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 exists c1 r1 q1 p1 claim1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after c1 r1 q1 seed p1 /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q1 p1 claim1 /\low 39(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)=low 39(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ExtraCursor anchor offset)) /\plain_cursor claim1.
Proof.
 move=>Init Domain Run Trace Link[State[Offset Chain]]Clear NoCapture.
 have[Cache Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_false _ Clear.
 have Reset:is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { by rewrite(FetchResetAliases.FetchResetAliases.shared_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))-(FetchResetAliases.FetchResetAliases.cache_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)). }
 have Flush:is_zero(Store.acc 47254%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { by rewrite(proj1(proj2(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))Redirect. }
 have[NoFire[Mask IBFReset]]:=CFNoCaptureControlFacts.CFNoCaptureControlFacts.actual_no_capture choices initial whole before records Run Reset Flush NoCapture.
 have Cases:
 (Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2 1 /\
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) /\
 (Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] \/Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false])) \/
 (exists wait3,Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2(if wait3 then 3 else 2) /\
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=true /\
 Store.acc 51288%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))).
 { destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Known].
   exact(IBFExtraNoFireActualStep.IBFExtraNoFireActualStep.actual_two_views choices _ _ _ _ _ _ _ v0 v1 State NoFire Mask IBFReset). }
 destruct Cases as[[NextState[NextOffset NoPop]]|[wait3[NextState[Overwrite Saved]]]].
 - have NoPop0:is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true \/Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false].
   { destruct NoPop as[Empty|Ready];[left;by rewrite Empty|by right]. }
   have After:=IMCFetchRequestNoPopAnchor.IMCFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Clear NoPop0.
   destruct After as(c1&r1&q1&p1&NextTrace&NextChain).
   exists c1,r1,q1,p1,(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ExtraCursor anchor offset). split;first exact NextTrace. split;last (split;[reflexivity|exact I]).
   split;first exact NextState. split;last exact NextChain.
   by rewrite NextOffset Offset ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 3)).
 - have Active:=IBFCarryPCInputValid.IBFCarryPCInputValid.overwrite_requires_input(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Overwrite.
   have PC:=IMCFetchNextInputSpan.IMCFetchNextInputSpan.actual_input_pc choices reset_sample initial whole before cache relay q seed pending anchor Init Domain Trace Chain Active.
   have Source:Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ExtraCursor anchor offset).
   { rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Mask)PC Offset.
     by rewrite IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.low_three (low_low _ (leqnn 3)). }
   have After:=IMCIdleWaitingCursor.IMCIdleWaitingCursor.history_next choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link.
   destruct After as(c1&r1&q1&p1&NextTrace).
   have[start NextChain]:=IMCFetchRequestChainHistory.IMCFetchRequestChainHistory.invariant choices reset_sample initial whole after c1 r1 q1 seed p1 Init Domain NextTrace.
   exists c1,r1,q1,p1,(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.WaitingCursor(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ExtraCursor anchor offset))start wait3).
   split;first exact NextTrace. split.
   + split;first exact NextState. split;last exact NextChain.
     by rewrite Saved Source ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 39)).
   + split;[exact(low_low _ (leqnn 39))|exact I].
Qed.
Lemma low_next_cf claim:low 39(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim)=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim.
Proof.
 destruct claim as[anchor|anchor offset|saved anchor jump|arch raw];cbn[IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc];try exact(low_low _ (leqnn 39)).
 have Width:size(cat(low 3 offset)(extract 38 3 anchor))=39 by rewrite size_cat size_low size_extract.
 by rewrite -{1}Width low_size.
Qed.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 plain_cursor claim ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices before q pending claim ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->
 is_zero(Store.acc 47215%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 exists c1 r1 q1 p1 claim1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after c1 r1 q1 seed p1 /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q1 p1 claim1 /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim /\plain_cursor claim1.
Proof.
 move=>Init Domain Run Trace Link Plain Realized Clear NoCapture.
 have Cases:exists c1 r1 q1 p1 claim1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after c1 r1 q1 seed p1 /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q1 p1 claim1 /\low 39(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)=low 39(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim) /\plain_cursor claim1.
 { destruct claim as[anchor|anchor offset|saved anchor jump|arch raw].
   - exact(actual_idle_waiting choices reset_sample initial whole before after records cache relay q seed pending(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor)Init Domain Run Trace Link I Realized Clear NoCapture).
   - exact(actual_extra choices reset_sample initial whole before after records cache relay q seed pending anchor offset Init Domain Run Trace Link Realized Clear NoCapture).
   - exact(actual_idle_waiting choices reset_sample initial whole before after records cache relay q seed pending(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.WaitingCursor saved anchor jump)Init Domain Run Trace Link I Realized Clear NoCapture).
   - contradiction. }
 destruct Cases as(c1&r1&q1&p1&claim1&NextTrace&NextCursor&PC&NextPlain).
 exists c1,r1,q1,p1,claim1. split;first exact NextTrace. split;first exact NextCursor. split;last exact NextPlain.
 by rewrite !low_next_cf in PC.
Qed.
Print Assumptions actual_step.
End IMCPCPlainCursorNoCapture.
