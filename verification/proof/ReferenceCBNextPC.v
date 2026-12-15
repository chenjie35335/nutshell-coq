From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCBSetPC ReferenceCBExplicitTarget ReferenceCBTargetArithmetic ReferenceCBImmediate ReferencePCCompressedInstructionLength ReferenceCJumpExplicitPC DecoderMaskProjection IMNoExceptionPCControl.
Module ReferenceCBNextPC.











Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma compressed_encoding op:
 is_zero(Store.acc(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2.
Proof.
 move=>Active.
 have Pattern:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.row op)view(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.ordinary_member op)ltac:(by rewrite ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard_identity).
 have Mask:low 2(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.row op))=ones 2 by destruct op;reflexivity.
 have Literal:low 2(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.row op))=[::true;false]by destruct op;reflexivity.
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))_ _ Mask Pattern.
 rewrite(low_low _ (erefl true:2<=32))Literal in Low. by rewrite Low.
Qed.
Theorem actual_next op:
 is_zero(Store.acc(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then
 if ReferenceCBDecision.ReferenceCBDecision.taken op(ReferenceCBDecision.ReferenceCBDecision.register_value view)then
 low 64(LoFirrtl.addB_ext(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(ReferenceCBImmediate.ReferenceCBImmediate.offset(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))
 else low 64(LoFirrtl.addB_ext(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 2))
 else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Active Clear. have[Valid _]:=ReferenceCBPrimeSource.ReferenceCBPrimeSource.active_instruction view op Active.
 rewrite(IMNoExceptionPCControl.IMNoExceptionPCControl.reference_next_no_exception view Clear).
 case Reset:(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Flag:=ReferenceCBSetPC.ReferenceCBSetPC.sequential_flag view op Active Clear Reset.
 have Cond:=ReferenceCBDecision.ReferenceCBDecision.actual_condition view op Active.
 rewrite Valid Flag.
 case Taken:(ReferenceCBDecision.ReferenceCBDecision.taken op(ReferenceCBDecision.ReferenceCBDecision.register_value view)).
 - have Chosen:low 64(Store.acc 15239%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=low 64(Store.acc(ReferenceCBExplicitTarget.ReferenceCBExplicitTarget.output op)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { destruct op;[exact(ReferenceCJumpExplicitPC.ReferenceCJumpExplicitPC.cbeqz_explicit view Active)|exact(ReferenceCJumpExplicitPC.ReferenceCJumpExplicitPC.cbnez_explicit view Active)]. }
   rewrite Chosen(ReferenceCBExplicitTarget.ReferenceCBExplicitTarget.branch_mux view op)Cond Taken(ReferenceCBTargetArithmetic.ReferenceCBTargetArithmetic.actual_target view op)(low_low _ (leqnn 64))(ReferenceCBImmediate.ReferenceCBImmediate.actual_immediate view op Active). reflexivity.
 - rewrite(ReferencePCCompressedInstructionLength.ReferencePCCompressedInstructionLength.compressed_encoding_candidate view(compressed_encoding op Active))(low_low _ (leqnn 64)). reflexivity.
Qed.
End Actual.
Print Assumptions actual_next.
End ReferenceCBNextPC.
