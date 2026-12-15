From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCJointInvariantDraft FetchResolvedRedirectRecovery FetchRedirectPipelineCancellation DUTIBFStateBindings DUTIBFStateInitialization.
Module IMCRedirectCursorStep.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 46594%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 exists c1 r1 q1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after c1 r1 q1 seed None /\
 IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices after q1=[::] /\
 Store.acc 51583%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q1 None(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput(low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))).
Proof.
 move=>Init Domain Run Trace Link Reset Redirect.
 have Cancel:IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=true by rewrite/IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel Redirect /= orbT.
 have Physical:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.physical _ _ _ _ _ _ _ _ _ Trace.
 have[Joint _]:=IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.facts _ _ _ _ _ _ _ _ Physical.
 have[head[enq[reset[Bound[Head[Enq[ResetWord Next]]]]]]]:=IMCFetchNonemptyRequestTagsStep.IMCFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Init Domain Run Link Joint.
 have[dequeue Order]:=IMCFetchRequestSourceList.IMCFetchRequestSourceList.actual_step choices initial whole before after cache relay q seed head enq reset Physical Link Bound Head Enq ResetWord.
 rewrite Cancel in Order.
 have After:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.step choices initial whole before after cache relay q seed pending records head enq reset Trace Run Link Bound Head Enq ResetWord Next.
 rewrite/IMCFetchActivePendingStep.IMCFetchActivePendingStep.advance Cancel in After.
 have Recovery:Store.acc 51583%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) /\
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2 0.
 { destruct Link as[k older i0 s0 i1 s1 tok stores entry labels cache0 query output v0 v1 Actual Prefix Known].
   have[PC[_ Idle]]:=FetchResolvedRedirectRecovery.FetchResolvedRedirectRecovery.redirect_effect choices _ _ _ _ _ _ _ v0 v1 k None Reset Redirect.
   split.
   - by rewrite PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
   - rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame).
     exact Idle. }
 destruct Recovery as[PC Idle].
 eexists;eexists;eexists. split;first exact After. split;first exact Order. split;first exact PC.
 split;first exact Idle.
 by rewrite Order /= PC low_low.
Qed.
Print Assumptions actual_step.
End IMCRedirectCursorStep.
