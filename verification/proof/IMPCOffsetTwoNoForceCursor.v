From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCForceConcreteCursorStep IMPCForceSequentialPrediction IMPCStrongNoCaptureCases.
Module IMPCOffsetTwoNoForceCursor.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Fields:=FetchQueueFields.FetchQueueFields.
Module I:=IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.
Definition claim choices(current:P.point choices):=J.ExtraCursor(Store.acc 46566%num(Debt.point_store choices current))(from_nat 3 6).
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending extra:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(Debt.point_store choices before) ->
 Store.acc 51294%num(Debt.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(Debt.point_store choices before)=from_nat 3 2 ->
 nth false(Store.acc 46500%num(Debt.point_store choices before))1=false ->
 (extract 2 0(Store.acc 46564%num(Debt.point_store choices before))==from_nat 3 4)=false ->
 exists c1 r1 q1 p1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 J.cursor_realized choices after q1 p1(claim choices before) /\
 J.next_cf_pc(claim choices before)=Store.acc 51298%num(Debt.point_store choices before).
Proof.
 move=>Init Domain Run Trace Link Capture State Offset Branch NoForce.
 have[V0[R0[Ordinary[Input[Mask[Reset[QueueReset QueueFlush]]]]]]]:=F.actual_capture choices initial whole before records Run Domain Capture.
 have Ready:Store.acc 46318%num(Debt.point_store choices before)=[::false].
 { rewrite(IBFOffsetTwoActualReady.IBFOffsetTwoActualReady.actual_ready(P.actual choices before)extra State Offset Ordinary Branch Input Mask)NoForce andbF. reflexivity. }
 have[NextOffset NextState]:=IBFOffsetTwoActualStep.IBFOffsetTwoActualStep.actual_step choices initial whole before after records extra Run Link State Offset Ordinary Branch V0 R0 Mask Reset.
 have Active:is_zero(Store.acc 46570%num(Debt.point_store choices before))=false by rewrite Input.
 have Clear:=IMIdleWaitingCursor.IMIdleWaitingCursor.clear_cancel choices before(proj1 Capture)(proj1(proj2 Capture)).
 have[anchor Chain]:=IMFetchRequestChainHistory.IMFetchRequestChainHistory.invariant choices reset_sample initial whole before cache relay q seed pending Init Domain Trace.
 have PC:=IMFetchNextInputSpan.IMFetchNextInputSpan.actual_input_pc choices reset_sample initial whole before cache relay q seed pending anchor Init Domain Trace Chain Active.
 have[c1[r1[q1[p1[After NextChain]]]]]:=IMFetchRequestNoPopAnchor.IMFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Clear(or_intror Ready).
 exists c1,r1,q1,p1. split;first exact After. split.
 - split;first exact NextState. split;first exact NextOffset.
   change(FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from(Store.acc 46566%num(Debt.point_store choices before))(IMFetchRequestSourceList.IMFetchRequestSourceList.queued choices after q1++IMFetchRequestSourceList.IMFetchRequestSourceList.pending_sources p1)(IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.pc choices after)).
   by rewrite PC.
 - have Source:Store.acc 51299%num(Debt.point_store choices before)=cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices before))).
   { destruct extra.
     - have OldOffset:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.actual_offset choices initial whole before records Run State Offset.
       by rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(P.actual choices before)State Mask)OldOffset.
     - have Route:=A.lane_reference_connection(P.actual choices before)46566%num 46565%num 39
       ltac:(apply(Fields.connection_pending 15598 46566%num 46565%num);cbn[Fields.connections List.In];tauto)
       ltac:(apply Fields.field_type;cbn[Fields.typed_fields List.In];tauto).
       have Width:size(Store.acc 46566%num(Debt.point_store choices before))=39 by rewrite Route Fit.fit_uint_low size_low.
       have Parts:=I.packet_parts _ Width(I.idle_input_offset(P.actual choices before)State Offset).
       rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc(P.actual choices before)State Mask).
       by rewrite -{1}Width low_size. }
   rewrite(IMPCForceSequentialPrediction.IMPCForceSequentialPrediction.actual_offset_two(P.actual choices before)extra State Offset Ordinary Branch Mask)/Debt.plus4 Source.
   rewrite(IBFExtraSamePacketPCAdvance.IBFExtraSamePacketPCAdvance.two_plus_four _ (size_extract 38 3(Store.acc 46566%num(Debt.point_store choices before)))). reflexivity.
Qed.
Print Assumptions actual_step.
End IMPCOffsetTwoNoForceCursor.
