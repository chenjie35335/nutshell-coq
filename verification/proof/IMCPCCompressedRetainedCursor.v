From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCJointInvariantDraft IMCCaptureControlFacts IMCFetchRequestChainHistory IMCFetchNextInputSpan IMCFetchRequestNoPopAnchor IBFCompressedRetainPrediction IBFCompressedOffsetActualStep IBFCompressedIdleRetainedPCStep IBFCompressedSamePacketPCAdvance IBFExtraEffectiveOffset FetchResetAliases FetchRedirectCancellation.
Module IMCPCCompressedRetainedCursor.







Definition point_store choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).



Definition claim choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(upper:bool):=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ExtraCursor(Store.acc 46566%num(point_store choices current))(from_nat 3(if upper then 6 else 2)).
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending extra upper:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(point_store choices before) ->
 Store.acc 51294%num(point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(point_store choices before)=from_nat 3(if upper then 4 else 0) ->
 nth false(Store.acc 46500%num(point_store choices before))0=false ->
 Store.acc 51324%num(point_store choices before)=[::true] ->
 exists c1 r1 q1 p1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after c1 r1 q1 seed p1 /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q1 p1(claim choices before upper) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(claim choices before upper)=Store.acc 51298%num(point_store choices before).
Proof.
 move=>Init Domain Run Trace Link Capture State Offset Branch Compressed.
 have[V0[R0[Input[Mask[Reset[QueueReset QueueFlush]]]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole before records Run Capture.
 have Ready:Store.acc 46318%num(point_store choices before)=[::false].
 { rewrite(IBFCompressedRetainActualReady.IBFCompressedRetainActualReady.actual_ready(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)extra upper State Offset Compressed Branch Input Mask). reflexivity. }
 have[NextOffset NextState]:=IBFCompressedOffsetActualStep.IBFCompressedOffsetActualStep.actual_step choices initial whole before after records extra upper Run Link State Offset Compressed Branch V0 R0 Mask Reset.
 have Active:is_zero(Store.acc 46570%num(point_store choices before))=false by rewrite Input.
 have Clear:IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(point_store choices before)=false.
 { have Rst:=proj1 Capture. have Fl:=proj1(proj2 Capture).
   have Cache:is_zero(Store.acc 157%num(point_store choices before))=true.
   { rewrite(FetchResetAliases.FetchResetAliases.cache_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))-(FetchResetAliases.FetchResetAliases.shared_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)). exact Rst. }
   have[_[Front _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
   rewrite Front in Fl. unfold IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel. rewrite Cache /=.
   case Test:(is_zero(Store.acc 46584%num(point_store choices before)));first reflexivity. by rewrite Test in Fl. }
 have[anchor Chain]:=IMCFetchRequestChainHistory.IMCFetchRequestChainHistory.invariant choices reset_sample initial whole before cache relay q seed pending Init Domain Trace.
 have PC:=IMCFetchNextInputSpan.IMCFetchNextInputSpan.actual_input_pc choices reset_sample initial whole before cache relay q seed pending anchor Init Domain Trace Chain Active.
 have[c1[r1[q1[p1[After NextChain]]]]]:=IMCFetchRequestNoPopAnchor.IMCFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Clear(or_intror Ready).
 exists c1,r1,q1,p1. split;first exact After. split.
 - split;first exact NextState. split;first exact NextOffset.
   change(FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from(Store.acc 46566%num(point_store choices before))(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices after q1++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources p1)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices after)).
   by rewrite PC.
 - have Source:Store.acc 51299%num(point_store choices before)=cat(from_nat 3(if upper then 4 else 0))(extract 38 3(Store.acc 46566%num(point_store choices before))).
   { destruct extra.
     - have Width:=IBFOffsetReachableShape.IBFOffsetReachableShape.current_size choices initial whole before records Run.
       have OldOffset:Store.acc 51292%num(point_store choices before)=from_nat 3(if upper then 4 else 0).
       { rewrite(IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.raw_source(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State)(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)in Offset. exact Offset. }
       by rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Mask)OldOffset.
     - have Route:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46566%num 46565%num 39
       ltac:(apply(FetchQueueFields.FetchQueueFields.connection_pending 15598 46566%num 46565%num);cbn[FetchQueueFields.FetchQueueFields.connections List.In];tauto)
       ltac:(apply FetchQueueFields.FetchQueueFields.field_type;cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
       have Width:size(Store.acc 46566%num(point_store choices before))=39 by rewrite Route ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
       have Parts:=IBFCompressedIdleRetainedPCStep.IBFCompressedIdleRetainedPCStep.packet_parts _ upper Width(IBFCompressedIdleRetainedPCStep.IBFCompressedIdleRetainedPCStep.idle_input_offset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)upper State Offset).
       rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Mask).
       by rewrite -{1}Width low_size. }
   have Fire:(lsb(Store.acc 46226%num(point_store choices before))&&lsb(Store.acc 46490%num(point_store choices before)))=true by rewrite V0 R0.
   rewrite(IBFCompressedRetainPrediction.IBFCompressedRetainPrediction.actual_retained(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)extra upper State Offset Compressed Branch Fire Mask)/IBFCompressedRetainPrediction.IBFCompressedRetainPrediction.plus2 Source.
   rewrite(IBFCompressedSamePacketPCAdvance.IBFCompressedSamePacketPCAdvance.two_plus_four _ upper (size_extract 38 3(Store.acc 46566%num(point_store choices before)))). reflexivity.
Qed.
Print Assumptions actual_step.
End IMCPCCompressedRetainedCursor.
