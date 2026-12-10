From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaLagNextRelation MisaReferenceActualChoice MisaReferenceClockEffects MisaActualWrite MisaOldStateFeedback MisaResetOverwriteAnchors ParameterizedRFTransitionCone.
Module MisaLagHoldStep.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module R:=MisaLagNextRelation.MisaLagNextRelation.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module O:=MisaOldStateFeedback.MisaOldStateFeedback.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem actual_hold_step choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:V.edge_view choices p0 older i0 s0)(middle:V.edge_view choices p1 s0 i1 s1)(current:V.edge_view choices p2 s1 i2 s2):
 R.relation before middle ->is_zero(Store.acc 43903%num(A.lane_store before))=true ->
 S.choice_10205(A.lane_store current)=None ->R.relation middle current.
Proof.
 move=>IH NoWrite NoneChoice.
 have RefHold:Store.acc 9848%num(A.lane_store current)=C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store current)).
 { rewrite(S.actual_output_payload current)NoneChoice.
   change(C.fit(Fuint 64)(Store.acc 14662%num(A.lane_store current))=C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store current))).
   by rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_old current)P.fit_idempotent. }
 case CurrentReset:(is_zero(Store.acc 41544%num(A.lane_store current))).
 - case MiddleReset:(is_zero(Store.acc 41544%num(A.lane_store middle))).
   + case BeforeReset:(is_zero(Store.acc 41544%num(A.lane_store before))).
     * have DutNext:=MisaActualWrite.MisaActualWrite.actual_update before BeforeReset.
       rewrite NoWrite in DutNext.
       unfold R.relation,R.expected.
       rewrite(R.reference_next_output current)CurrentReset MiddleReset RefHold
        (O.adjacent_reference choices p1 p2 s0 i1 s1 i2 s2 middle current)IH /R.expected MiddleReset BeforeReset
        (MisaResetOverwriteAnchors.MisaResetOverwriteAnchors.adjacent_dut choices p0 p1 older i0 s0 i1 s1 before middle)DutNext !P.fit_idempotent.
       reflexivity.
     * exact(R.actual_reset_relation choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before middle current BeforeReset).
   + have[_ Ref]:=MisaResetOverwriteAnchors.MisaResetOverwriteAnchors.reset_recovers_common_registers choices p1 p2 s0 i1 s1 i2 s2 middle current MiddleReset.
     unfold R.relation,R.expected. rewrite(R.reference_next_output current)CurrentReset MiddleReset RefHold Ref. reflexivity.
 - unfold R.relation,R.expected. by rewrite(R.reference_next_output current)CurrentReset.
Qed.
Print Assumptions actual_hold_step.
End MisaLagHoldStep.
