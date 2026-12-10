From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaLagNextRelation MisaResetOverwriteAnchors MisaResetEpochRecovery MisaWriteConsume MisaWritePhaseControl MisaActualWrite MisaOldStateFeedback CSRResetBubbles ParameterizedRFTransitionCone.
Module MisaLagBubbleStep.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module R:=MisaLagNextRelation.MisaLagNextRelation.
Module O:=MisaOldStateFeedback.MisaOldStateFeedback.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
(* A genuine invalid-checker bubble cannot hide an unreset MISA write:
   actualwrite forces consume and excludes EXflush. No CSR opcode assumption. *)
Theorem actual_bubble_step choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:V.edge_view choices p0 older i0 s0)(middle:V.edge_view choices p1 s0 i1 s1)(current:V.edge_view choices p2 s1 i2 s2):
 R.relation before middle ->Store.acc 9772%num(A.lane_store current)=[::false] ->R.relation middle current.
Proof.
 move=>IH Invalid.
 case CurrentReset:(is_zero(Store.acc 41544%num(A.lane_store current))).
 - case MiddleReset:(is_zero(Store.acc 41544%num(A.lane_store middle))).
   + case BeforeReset:(is_zero(Store.acc 41544%num(A.lane_store before))).
     * have NoWrite:is_zero(Store.acc 43903%num(A.lane_store before))=true.
       { case Write:(is_zero(Store.acc 43903%num(A.lane_store before)));first reflexivity.
         have Flush:=MisaWritePhaseControl.MisaWritePhaseControl.write_disables_flush before Write.
         have Consume:=MisaWriteConsume.MisaWriteConsume.actual_write_consumes before Write.
         have Valid:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before middle current.
         rewrite MiddleReset BeforeReset Flush Consume in Valid.
         rewrite Invalid in Valid. discriminate Valid. }
       have DutNext:=MisaActualWrite.MisaActualWrite.actual_update before BeforeReset.
       rewrite NoWrite in DutNext.
       unfold R.relation,R.expected.
       rewrite(R.reference_next_output current)CurrentReset(MisaResetEpochRecovery.MisaResetEpochRecovery.invalid_output current Invalid)
        (O.adjacent_reference choices p1 p2 s0 i1 s1 i2 s2 middle current)IH /R.expected MiddleReset BeforeReset
        (MisaResetOverwriteAnchors.MisaResetOverwriteAnchors.adjacent_dut choices p0 p1 older i0 s0 i1 s1 before middle)DutNext !P.fit_idempotent.
       reflexivity.
     * exact(R.actual_reset_relation choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before middle current BeforeReset).
   + have[_ Ref]:=MisaResetOverwriteAnchors.MisaResetOverwriteAnchors.reset_recovers_common_registers choices p1 p2 s0 i1 s1 i2 s2 middle current MiddleReset.
     unfold R.relation,R.expected. rewrite(R.reference_next_output current)CurrentReset MiddleReset
      (MisaResetEpochRecovery.MisaResetEpochRecovery.invalid_output current Invalid)Ref. reflexivity.
 - unfold R.relation,R.expected. by rewrite(R.reference_next_output current)CurrentReset.
Qed.
Print Assumptions actual_bubble_step.
End MisaLagBubbleStep.
