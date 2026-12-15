From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FrontendDecoderSourceLedger FrontendCFQueueHandshake DUTFrontendPipelineFields.
Module FrontendDecoderEnqueueConsumed.

  



Lemma selected_reset_enqueue position te store:
 NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position te store=NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input0 ->
 is_zero(Store.acc 2%num store)=true /\ is_zero(Store.acc 2225%num store)=false.
Proof.
 unfold NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.select.
 case Reset:(is_zero(Store.acc 2%num store));last discriminate.
 case Enqueue:(is_zero(Store.acc 2225%num store));first discriminate.
 move=>_. by split.
Qed.
Theorem actual_gates choices initial whole current entry last origins items sources position:
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->
 NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input0 ->
 is_zero(Store.acc 1343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true /\
 is_zero(Store.acc 47257%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false.
Proof.
 move=>Flow Selected.
 have[Reset Enqueue]:=selected_reset_enqueue _ _ _ Selected.
 have[_ Decoder]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Flow.
 have Facts:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.pointer_facts _ _ _ _ _ _ Decoder.
 have Fire:=FrontendCFQueueHandshake.FrontendCFQueueHandshake.actual_fire_equals_enqueue(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Facts.
 have ResetValue:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)1343%num 2%num 1
   ltac:(apply NutProof.DUTFrontendPipelineFields.DUTFrontendPipelineFields.statement_pending;cbn[NutProof.DUTFrontendPipelineFields.DUTFrontendPipelineFields.statements List.In];tauto)
   ltac:(apply NutProof.DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type;cbn[NutProof.DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 split;last by rewrite Fire.
 rewrite ResetValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(is_zero_zeros Reset)low_zeros.
 exact(zeros_is_zero 1).
Qed.
Theorem actual_consumed_if_clear choices initial whole current entry last origins items sources position:
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->
 NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input0 ->
 is_zero(Store.acc 47254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))entry=entry.
Proof.
 move=>Flow Selected Clear.
 have[Reset Fire]:=actual_gates _ _ _ _ _ _ _ _ _ position Flow Selected.
 by rewrite /NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed Reset Fire Clear.
Qed.
(* Physical packet writes also occur on flush edges. Those writes do not
   survive the actual logical FIFO cancellation, so keep that branch. *)
Theorem actual_consumed_or_flush choices initial whole current entry last origins items sources position:
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->
 NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input0 ->
 (is_zero(Store.acc 47254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true /\
  NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))entry=entry) \/
 (is_zero(Store.acc 47254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false /\
  NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))entry=None).
Proof.
 move=>Flow Selected. have[Reset Fire]:=actual_gates _ _ _ _ _ _ _ _ _ position Flow Selected.
 unfold NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed. rewrite Reset Fire.
 case Flush:(is_zero(Store.acc 47254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
 - left. by split.
 - right. by split.
Qed.
Print Assumptions actual_consumed_or_flush.
End FrontendDecoderEnqueueConsumed.
