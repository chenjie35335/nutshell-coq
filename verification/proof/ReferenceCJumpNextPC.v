From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCJumpSetPC ReferenceCJumpExplicitPC ReferenceCJumpArithmetic ReferenceCRegisterJumpTarget IMNoExceptionPCControl.
Module ReferenceCJumpNextPC.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem cj_next:
 is_zero(Store.acc 26832%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then
 low 64(LoFirrtl.addB_ext(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Active Valid Clear. rewrite(IMNoExceptionPCControl.IMNoExceptionPCControl.reference_next_no_exception view Clear).
 case Reset:(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Flag:=ReferenceCJumpSetPC.ReferenceCJumpSetPC.explicit_flag view(ReferenceCJumpSetPC.ReferenceCJumpSetPC.cj_setpc view Active)Valid Clear Reset.
 rewrite Valid Flag(ReferenceCJumpExplicitPC.ReferenceCJumpExplicitPC.cj_explicit view Active)(ReferenceCJumpArithmetic.ReferenceCJumpArithmetic.actual_jump_target view)(low_low _ (leqnn 64)). reflexivity.
Qed.
Theorem cjr_next:
 is_zero(Store.acc 26805%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then
 low 64([::false]++extract 63 1(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Active Valid Clear. rewrite(IMNoExceptionPCControl.IMNoExceptionPCControl.reference_next_no_exception view Clear).
 case Reset:(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Flag:=ReferenceCJumpSetPC.ReferenceCJumpSetPC.explicit_flag view(ReferenceCJumpSetPC.ReferenceCJumpSetPC.cjr_setpc view Active)Valid Clear Reset.
 rewrite Valid Flag(ReferenceCJumpExplicitPC.ReferenceCJumpExplicitPC.cjr_explicit view Active)(ReferenceCRegisterJumpTarget.ReferenceCRegisterJumpTarget.actual_target view ReferenceCRegisterJumpTarget.ReferenceCRegisterJumpTarget.CJR). reflexivity.
Qed.
Theorem cjalr_next:
 is_zero(Store.acc 26790%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then
 low 64([::false]++extract 63 1(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Active Valid Clear. rewrite(IMNoExceptionPCControl.IMNoExceptionPCControl.reference_next_no_exception view Clear).
 case Reset:(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Flag:=ReferenceCJumpSetPC.ReferenceCJumpSetPC.explicit_flag view(ReferenceCJumpSetPC.ReferenceCJumpSetPC.cjalr_setpc view Active)Valid Clear Reset.
 rewrite Valid Flag(ReferenceCJumpExplicitPC.ReferenceCJumpExplicitPC.cjalr_explicit view Active)(ReferenceCRegisterJumpTarget.ReferenceCRegisterJumpTarget.actual_target view ReferenceCRegisterJumpTarget.ReferenceCRegisterJumpTarget.CJALR). reflexivity.
Qed.
End Actual.
End ReferenceCJumpNextPC.
