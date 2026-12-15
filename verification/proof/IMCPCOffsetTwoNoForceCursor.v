From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCForceConcreteCursorStep IMCPCForceSequentialPrediction IMCIdleWaitingCursor IBFEffectiveSixActualCarry IBFIdleRetainedNoForcePCStep IMCFetchRequestChainHistory IMCFetchNextInputSpan IMCFetchRequestNoPopAnchor IBFExtraEffectiveOffset IBFExtraSamePacketPCAdvance.
Module IMCPCOffsetTwoNoForceCursor.











Definition claim choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ExtraCursor(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices current))(from_nat 3 6).
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending extra:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->
 Store.acc 51294%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 3 2 ->
 nth false(Store.acc 46500%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))1=false ->
 (extract 2 0(Store.acc 46564%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))==from_nat 3 4)=false ->
 Store.acc 51324%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::false] ->
 exists c1 r1 q1 p1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after c1 r1 q1 seed p1 /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q1 p1(claim choices before) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(claim choices before)=Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before).
Proof.
 move=>Init Domain Run Trace Link Capture State Offset Branch NoForce Ordinary.
 have[V0[R0[Input[Mask[Reset[QueueReset QueueFlush]]]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole before records Run Capture.
 have Ready:Store.acc 46318%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::false].
 { rewrite(IBFOffsetTwoActualReady.IBFOffsetTwoActualReady.actual_ready(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)extra State Offset Ordinary Branch Input Mask)NoForce andbF. reflexivity. }
 have[NextOffset NextState]:=IBFOffsetTwoActualStep.IBFOffsetTwoActualStep.actual_step choices initial whole before after records extra Run Link State Offset Ordinary Branch V0 R0 Mask Reset.
 have Active:is_zero(Store.acc 46570%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=false by rewrite Input.
 have Clear:=IMCIdleWaitingCursor.IMCIdleWaitingCursor.clear_cancel choices before(proj1 Capture)(proj1(proj2 Capture)).
 have[anchor Chain]:=IMCFetchRequestChainHistory.IMCFetchRequestChainHistory.invariant choices reset_sample initial whole before cache relay q seed pending Init Domain Trace.
 have PC:=IMCFetchNextInputSpan.IMCFetchNextInputSpan.actual_input_pc choices reset_sample initial whole before cache relay q seed pending anchor Init Domain Trace Chain Active.
 have[c1[r1[q1[p1[After NextChain]]]]]:=IMCFetchRequestNoPopAnchor.IMCFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Clear(or_intror Ready).
 exists c1,r1,q1,p1. split;first exact After. split.
 - split;first exact NextState. split;first exact NextOffset.
   change(FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices after q1++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources p1)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices after)).
   by rewrite PC.
 - have Source:Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
   { destruct extra.
     - have OldOffset:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.actual_offset choices initial whole before records Run State Offset.
       by rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Mask)OldOffset.
     - have Route:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46566%num 46565%num 39
       ltac:(apply(FetchQueueFields.FetchQueueFields.connection_pending 15598 46566%num 46565%num);cbn[FetchQueueFields.FetchQueueFields.connections List.In];tauto)
       ltac:(apply FetchQueueFields.FetchQueueFields.field_type;cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
       have Width:size(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=39 by rewrite Route ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
       have Parts:=IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.packet_parts _ Width(IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.idle_input_offset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Offset).
       rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Mask).
       by rewrite -{1}Width low_size. }
   rewrite(IMCPCForceSequentialPrediction.IMCPCForceSequentialPrediction.actual_offset_two(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)extra State Offset Ordinary Branch Mask)/IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4 Source.
   rewrite(IBFExtraSamePacketPCAdvance.IBFExtraSamePacketPCAdvance.two_plus_four _ (size_extract 38 3(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)))). reflexivity.
Qed.
Print Assumptions actual_step.
End IMCPCOffsetTwoNoForceCursor.
