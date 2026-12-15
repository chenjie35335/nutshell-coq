From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCFetchSourceFields IMCPCForceBirthSound IMCFetchRequestConsumeAnchor IMCFetchRequestHeadChainFields IBFOffsetTwoActualReady IBFOffsetTwoActualStep.
Module IMCPCForceConcreteCursorStep.











Definition claim choices(before:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ExtraCursor(Store.acc 46564%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))(from_nat 3 6).
Definition cause choices(before:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ForceUpper(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before).
Lemma endpoint choices(before:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):
 low 39(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(claim choices before))=low 39(IMCPCFetchSourceFields.IMCPCFetchSourceFields.crossing_pc choices before).
Proof. by rewrite/claim/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc/IMCPCFetchSourceFields.IMCPCFetchSourceFields.crossing_pc ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low. Qed.
Theorem actual_cursor choices reset_sample initial whole before after records cache relay q seed pending extra:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->
 Store.acc 51294%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 3 2 ->
 nth false(Store.acc 46500%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))1=false ->
 (extract 2 0(Store.acc 46564%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))==from_nat 3 4)=true ->
 Store.acc 51324%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::false] ->
 exists c1 r1 q1 p1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after c1 r1 q1 seed p1 /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q1 p1(claim choices before).
Proof.
 move=>Init Domain Run Trace Link Capture State Offset Branch Force Ordinary.
 have[V0[R0[Input[Mask[Reset[QueueReset QueueFlush]]]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole before records Run Capture.
 have Ready:Store.acc 46318%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::true].
 { rewrite(IBFOffsetTwoActualReady.IBFOffsetTwoActualReady.actual_ready(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)extra State Offset Ordinary Branch Input Mask)Force R0 V0. reflexivity. }
 have[NextOffset NextState]:=IBFOffsetTwoActualStep.IBFOffsetTwoActualStep.actual_step choices initial whole before after records extra Run Link State Offset Ordinary Branch V0 R0 Mask Reset.
 have Active:is_zero(Store.acc 46570%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=false by rewrite Input.
 have Fields:=IMCFetchRequestHeadChainFields.IMCFetchRequestHeadChainFields.actual_head choices reset_sample initial whole before cache relay q seed pending Init Domain Trace Active.
 destruct Fields as(e0 & t0 & i0 & r0 & Queue0 & Tag0 & Accepted & PC & NPC & Tail).
 have Consumed:=IMCFetchRequestConsumeAnchor.IMCFetchRequestConsumeAnchor.actual_consumption choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link Active Ready QueueReset QueueFlush.
 destruct Consumed as(e1 & t1 & i1 & r1 & c1 & relay1 & q1 & p1 & Queue1 & Tag1 & After & Chain).
 rewrite Queue0 in Queue1. injection Queue1 as Same _. subst e1.
 rewrite Tag0 in Tag1. injection Tag1 as SameId SameRequest. subst i1 r1.
 exists c1,relay1,q1,p1. split;first exact After.
 split;first exact NextState. split;first exact NextOffset.
 change(FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))
 (IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices after q1++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources p1)
 (IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices after)).
 by rewrite NPC.
Qed.
Theorem actual_pending choices initial whole before after records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.force_shape(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.pending choices initial whole after(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(claim choices before))(cause choices before).
Proof.
 move=>Run Link Capture Shape.
 exists before,after,(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)),(low 39(IMCPCFetchSourceFields.IMCPCFetchSourceFields.crossing_pc choices before)).
 split;first exact(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.force_birth choices initial whole before after records Run Link Capture Shape).
 split;first exact(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole after).
 split;first reflexivity. by rewrite endpoint low_low.
Qed.
Theorem actual_tail choices initial whole before after records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.force_shape(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.instance choices initial whole after)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))[::](IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(claim choices before))[::cause choices before].
Proof.
 move=>Run Domain Link Capture Shape.
 case Compatible:(extract 38 3(Store.acc 46564%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))==extract 38 3(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
 - have Good:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility(cause choices before) by apply/eqP;exact Compatible.
   left. rewrite endpoint. exact(IMCPCForceBirthSound.IMCPCForceBirthSound.actual_compatible choices initial whole before records Run Capture Shape Good).
 - right;left. exists(cause choices before). split;first by left.
   split.
   + move=>Good. have Eq:(extract 38 3(Store.acc 46564%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))==extract 38 3(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)))=true by apply/eqP;exact Good.
     by rewrite Eq in Compatible.
   + exact(actual_pending choices initial whole before after records Run Link Capture Shape).
Qed.
Print Assumptions actual_cursor.
Print Assumptions actual_pending.
Print Assumptions actual_tail.
End IMCPCForceConcreteCursorStep.
