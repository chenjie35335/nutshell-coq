From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCIdleOddHeadRetained IBFIdleOddPacketStall IBFIdleOddStateStep IBFIdleOddNoValid IMCNoCaptureSpan IMCFetchRequestNoPopAnchor IMCFetchRequestChainHistory FetchResetAliases FetchRedirectCancellation DUTIBFControlFields.
Module IMCIdleOddHeadEpoch.
Lemma controls{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store view)=false ->Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 46316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Clear. have[CacheReset Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_false _ Clear.
 have Width:size(Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite(FetchResetAliases.FetchResetAliases.queue_reset_equal view)(FetchResetAliases.FetchResetAliases.core_source view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Zero:is_zero(Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(FetchResetAliases.FetchResetAliases.queue_reset_equal view)-(FetchResetAliases.FetchResetAliases.cache_reset_equal view).
 have[b Word]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.width_one_bit _ Width.
 have ResetWord:Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite Word in Zero. destruct b;[discriminate Zero|exact Word]. }
 have[QueueFlush[_ Mask]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view.
 rewrite Redirect in QueueFlush. rewrite Redirect in Mask.
 exact(conj ResetWord(conj QueueFlush Mask)).
Qed.
Lemma no_capture choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 0 ->
 lsb(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=false ->~IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Run Domain State Odd Clear Capture.
 have[_[_ Mask]]:=controls(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Clear.
 have Effective:=IBFIdleOddPacketStall.IBFIdleOddPacketStall.raw_odd(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)State Odd.
 have Invalid:=IBFIdleOddNoValid.IBFIdleOddNoValid.actual_idle_odd_no_valid(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)State Effective Mask.
 have Output:=IBFIdleOddStateStep.IBFIdleOddStateStep.connected_value(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)9979 46226%num 51301%num 1
 ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite Invalid in Output.
 have[Valid _]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole current records Run Capture.
 rewrite Valid in Output. discriminate Output.
Qed.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 0 ->
 lsb(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->
 exists cache1 relay1 q1 pending1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after cache1 relay1 q1 seed pending1 /\
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2 0 /\
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=[::true] /\
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) /\
 ~IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
Proof.
 move=>Init Domain Run Trace Link State Odd Input Clear.
 have Flow:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.physical _ _ _ _ _ _ _ _ _ Trace.
 have[QueueReset[QueueFlush Mask]]:=controls(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Clear.
 have[Ready[State1[Input1 PCSame]]]:=IMCIdleOddHeadRetained.IMCIdleOddHeadRetained.actual_step choices initial whole before after cache relay q seed Flow Link State Odd Input QueueReset QueueFlush.
 have Connected:=IMCFetchRequestChainHistory.IMCFetchRequestChainHistory.invariant choices reset_sample initial whole before cache relay q seed pending Init Domain Trace.
 unfold IMCFetchRequestChainHistory.IMCFetchRequestChainHistory.coherent,FetchRequestSourceChainMath.FetchRequestSourceChainMath.connected in Connected. destruct Connected as[anchor Chain].
 have[cache1[relay1[q1[pending1[AfterTrace AfterChain]]]]]:=IMCFetchRequestNoPopAnchor.IMCFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Clear(or_intror Ready).
 exists cache1,relay1,q1,pending1. split;first exact AfterTrace. split;first exact State1. split;first exact Input1. split;first exact PCSame.
 exact(no_capture choices initial whole before records Run Domain State Odd Clear).
Qed.
Theorem actual_epoch choices reset_sample initial whole first current:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first current ->
 forall cache relay q seed pending,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole first cache relay q seed pending ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices first))=from_nat 2 0 ->
 lsb(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices first)))=true ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices first))=[::true] ->
 exists pivot cache1 relay1 q1 pending1,
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole pivot cache1 relay1 q1 seed pending1 /\
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=from_nat 2 0 /\
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=[::true] /\
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices first)) /\
 IMCNoCaptureSpan.IMCNoCaptureSpan.span choices initial whole first pivot /\IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole pivot current /\
 (IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot))=true \/pivot=current).
Proof.
 move=>Init Domain Path. induction Path as[current records Run|first before after records Path IH Run Link Eval];move=>cache relay q seed pending Trace State Odd Input.
 - exists current,cache,relay,q,pending. split;first exact Trace. split;first exact State. split;first exact Input. split;first reflexivity.
   split;first exact(IMCNoCaptureSpan.IMCNoCaptureSpan.same choices initial whole current). split;first exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment_here choices initial whole current records Run). by right.
 - have Found:=IH cache relay q seed pending Trace State Odd Input.
   destruct Found as(pivot & cache1 & relay1 & q1 & pending1 & PivotTrace & PivotState & PivotInput & SamePC & Prefix & Suffix & Event).
   destruct Event as[Canceled|Same].
   + exists pivot,cache1,relay1,q1,pending1. split;first exact PivotTrace. split;first exact PivotState. split;first exact PivotInput. split;first exact SamePC.
     split;first exact Prefix. split;last by left.
     exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.followed choices initial whole pivot before after records Suffix Run Link Eval).
   + subst pivot. case Clear:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
     * exists before,cache1,relay1,q1,pending1. split;first exact PivotTrace. split;first exact PivotState. split;first exact PivotInput. split;first exact SamePC.
       split;first exact Prefix. split;last by left.
       exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.followed choices initial whole before before after records(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment_here choices initial whole before records Run)Run Link Eval).
     * have Odd1:lsb(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true by rewrite SamePC.
       have[cache2[relay2[q2[pending2[AfterTrace[AfterState[AfterInput[AfterPC NoCapture]]]]]]]]:=actual_step choices reset_sample initial whole before after records cache1 relay1 q1 seed pending1 Init Domain Run PivotTrace Link PivotState Odd1 PivotInput Clear.
       exists after,cache2,relay2,q2,pending2. split;first exact AfterTrace. split;first exact AfterState. split;first exact AfterInput.
       split;first exact(Logic.eq_trans AfterPC SamePC). split;first exact(IMCNoCaptureSpan.IMCNoCaptureSpan.step choices initial whole first before after records Prefix Run Link NoCapture).
       split;first exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment_here choices initial whole after _(LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial whole before after records Run Link Eval)). by right.
Qed.
Print Assumptions actual_step.
Print Assumptions actual_epoch.
End IMCIdleOddHeadEpoch.
