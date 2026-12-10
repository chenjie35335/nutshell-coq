From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCForceBirthSound IMFetchRequestConsumeAnchor IMFetchRequestHeadChainFields IBFOffsetTwoActualReady IBFOffsetTwoActualStep.
Module IMPCForceConcreteCursorStep.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module First:=IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition claim choices(before:P.point choices):=J.ExtraCursor(Store.acc 46564%num(Debt.point_store choices before))(from_nat 3 6).
Definition cause choices(before:P.point choices):=J.ForceUpper(P.cycle choices before)(Debt.point_store choices before).
Lemma endpoint choices(before:P.point choices):
 low 39(J.next_cf_pc(claim choices before))=low 39(First.crossing_pc choices before).
Proof. by rewrite/claim/J.next_cf_pc/First.crossing_pc Fit.fit_uint_low low_low. Qed.
Theorem actual_cursor choices reset_sample initial whole before after records cache relay q seed pending extra:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(Debt.point_store choices before) ->
 Store.acc 51294%num(Debt.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(Debt.point_store choices before)=from_nat 3 2 ->
 nth false(Store.acc 46500%num(Debt.point_store choices before))1=false ->
 (extract 2 0(Store.acc 46564%num(Debt.point_store choices before))==from_nat 3 4)=true ->
 exists c1 r1 q1 p1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 J.cursor_realized choices after q1 p1(claim choices before).
Proof.
 move=>Init Domain Run Trace Link Capture State Offset Branch Force.
 have[V0[R0[Ordinary[Input[Mask[Reset[QueueReset QueueFlush]]]]]]]:=F.actual_capture choices initial whole before records Run Domain Capture.
 have Ready:Store.acc 46318%num(Debt.point_store choices before)=[::true].
 { rewrite(IBFOffsetTwoActualReady.IBFOffsetTwoActualReady.actual_ready(P.actual choices before)extra State Offset Ordinary Branch Input Mask)Force R0 V0. reflexivity. }
 have[NextOffset NextState]:=IBFOffsetTwoActualStep.IBFOffsetTwoActualStep.actual_step choices initial whole before after records extra Run Link State Offset Ordinary Branch V0 R0 Mask Reset.
 have Active:is_zero(Store.acc 46570%num(Debt.point_store choices before))=false by rewrite Input.
 have Fields:=IMFetchRequestHeadChainFields.IMFetchRequestHeadChainFields.actual_head choices reset_sample initial whole before cache relay q seed pending Init Domain Trace Active.
 destruct Fields as(e0 & t0 & i0 & r0 & Queue0 & Tag0 & Accepted & PC & NPC & Tail).
 have Consumed:=IMFetchRequestConsumeAnchor.IMFetchRequestConsumeAnchor.actual_consumption choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link Active Ready QueueReset QueueFlush.
 destruct Consumed as(e1 & t1 & i1 & r1 & c1 & relay1 & q1 & p1 & Queue1 & Tag1 & After & Chain).
 rewrite Queue0 in Queue1. injection Queue1 as Same _. subst e1.
 rewrite Tag0 in Tag1. injection Tag1 as SameId SameRequest. subst i1 r1.
 exists c1,relay1,q1,p1. split;first exact After.
 split;first exact NextState. split;first exact NextOffset.
 change(FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from(Store.acc 46564%num(A.lane_store(P.actual choices before)))
 (IMFetchRequestSourceList.IMFetchRequestSourceList.queued choices after q1++IMFetchRequestSourceList.IMFetchRequestSourceList.pending_sources p1)
 (IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.pc choices after)).
 by rewrite NPC.
Qed.
Theorem actual_pending choices initial whole before after records:
 S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(Debt.point_store choices before) ->Debt.force_shape(Debt.point_store choices before) ->
 Debt.pending choices initial whole after(Debt.plus4(Debt.point_store choices before))(J.next_cf_pc(claim choices before))(cause choices before).
Proof.
 move=>Run Link Capture Shape.
 exists before,after,(Debt.plus4(Debt.point_store choices before)),(low 39(First.crossing_pc choices before)).
 split;first exact(Debt.force_birth choices initial whole before after records Run Link Capture Shape).
 split;first exact(Debt.safe_here choices initial whole after).
 split;first reflexivity. by rewrite endpoint low_low.
Qed.
Theorem actual_tail choices initial whole before after records:
 S.execution choices initial whole before records ->D.domain choices initial whole ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(Debt.point_store choices before) ->Debt.force_shape(Debt.point_store choices before) ->
 K.cells_from(Debt.instance choices initial whole after)(Debt.plus4(Debt.point_store choices before))[::](J.next_cf_pc(claim choices before))[::cause choices before].
Proof.
 move=>Run Domain Link Capture Shape.
 case Compatible:(extract 38 3(Store.acc 46564%num(Debt.point_store choices before))==extract 38 3(Store.acc 46566%num(Debt.point_store choices before))).
 - have Good:J.raw_compatibility(cause choices before) by apply/eqP;exact Compatible.
   left. rewrite endpoint. exact(IMPCForceBirthSound.IMPCForceBirthSound.actual_compatible choices initial whole before records Run Domain Capture Shape Good).
 - right;left. exists(cause choices before). split;first by left.
   split.
   + move=>Good. have Eq:(extract 38 3(Store.acc 46564%num(Debt.point_store choices before))==extract 38 3(Store.acc 46566%num(Debt.point_store choices before)))=true by apply/eqP;exact Good.
     by rewrite Eq in Compatible.
   + exact(actual_pending choices initial whole before after records Run Link Capture Shape).
Qed.
Print Assumptions actual_cursor.
Print Assumptions actual_pending.
Print Assumptions actual_tail.
End IMPCForceConcreteCursorStep.
