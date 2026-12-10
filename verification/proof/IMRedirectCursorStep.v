From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCJointInvariantDraft FetchResolvedRedirectRecovery FetchRedirectPipelineCancellation DUTIBFStateBindings DUTIBFStateInitialization.
Module IMRedirectCursorStep.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module Flow:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module B:=DUTIBFStateBindings.DUTIBFStateBindings.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 46594%num(A.lane_store(P.actual choices before)))=true ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 exists c1 r1 q1,H.history choices initial whole after c1 r1 q1 seed None /\
 L.queued choices after q1=[::] /\
 Store.acc 51583%num(A.lane_store(P.actual choices after))=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))) /\
 J.cursor_realized choices after q1 None(J.AwaitInput(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))))).
Proof.
 move=>Init Domain Run Trace Link Reset Redirect.
 have Cancel:C.cancel(A.lane_store(P.actual choices before))=true by rewrite/C.cancel Redirect /= orbT.
 have Physical:=H.physical _ _ _ _ _ _ _ _ _ Trace.
 have[Joint _]:=Flow.facts _ _ _ _ _ _ _ _ Physical.
 have[head[enq[reset[Bound[Head[Enq[ResetWord Next]]]]]]]:=IMFetchNonemptyRequestTagsStep.IMFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Init Domain Run Link Joint.
 have[dequeue Order]:=L.actual_step choices initial whole before after cache relay q seed head enq reset Physical Link Bound Head Enq ResetWord.
 rewrite Cancel in Order.
 have After:=H.step choices initial whole before after cache relay q seed pending records head enq reset Trace Run Link Bound Head Enq ResetWord Next.
 rewrite/C.advance Cancel in After.
 have Recovery:Store.acc 51583%num(A.lane_store(P.actual choices after))=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))) /\
 Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2 0.
 { destruct Link as[k older i0 s0 i1 s1 tok stores entry labels cache0 query output v0 v1 Actual Prefix Known].
   have[PC[_ Idle]]:=FetchResolvedRedirectRecovery.FetchResolvedRedirectRecovery.redirect_effect choices _ _ _ _ _ _ _ v0 v1 k None Reset Redirect.
   split.
   - by rewrite PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
   - rewrite(A.lane_current_carry v1 51294%num 2 46572%num B.state_decl_prefix B.state_decl_suffix(V.view_state v0)(V.view_root v0)B.state_decl_split B.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame).
     exact Idle. }
 destruct Recovery as[PC Idle].
 eexists;eexists;eexists. split;first exact After. split;first exact Order. split;first exact PC.
 split;first exact Idle.
 by rewrite Order /= PC low_low.
Qed.
Print Assumptions actual_step.
End IMRedirectCursorStep.
