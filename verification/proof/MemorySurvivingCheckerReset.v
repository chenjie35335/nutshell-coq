From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryQueueResetReference PipelineResetCoherence EXWBCheckerTokenStep.
Module MemorySurvivingCheckerReset.
Theorem checker_survives_step {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) q k tokens id:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=Some id ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true.
Proof.
 move=> Slot.
 have[_ ResetEqual]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices phase previous inputs states view.
 rewrite(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset view q).
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens]in Slot. rewrite ResetEqual in Slot.
 case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Slot;first exact Reset.
 discriminate Slot.
Qed.
Theorem checker_survives_two_steps {choices p0 previous i0 s0 p1 past i1 s1}
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 previous i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 past i1 s1)q k tokens id:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store after)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens))=Some id ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=true /\ MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=true.
Proof.
 move=> Slot.
 have AfterNormal:=checker_survives_step after q k.+1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)id Slot.
 have AfterReset:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true.
 { by rewrite -(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset after q). }
 have[_ ResetEqual]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices p1 past i1 s1 after.
 split;last exact AfterNormal.
 rewrite(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset before q).
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in Slot.
 rewrite ResetEqual AfterReset in Slot.
 case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))in Slot;first exact Reset.
 discriminate Slot.
Qed.
Print Assumptions checker_survives_step.
Print Assumptions checker_survives_two_steps.
End MemorySurvivingCheckerReset.
