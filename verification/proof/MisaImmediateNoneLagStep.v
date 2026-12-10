From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaLagNextRelation MisaImmediateNoneNeutral MisaReferenceOwnerLedger MisaReferenceActualChoice MisaReferenceClockEffects MisaActualWrite MisaOldStateFeedback MisaResetOverwriteAnchors CSRReferenceDestination CSRResetBubbles ParameterizedRFTransitionCone.
Module MisaImmediateNoneLagStep.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Q:=MisaReferenceOwnerLedger.MisaReferenceOwnerLedger.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module R:=MisaLagNextRelation.MisaLagNextRelation.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module O:=MisaOldStateFeedback.MisaOldStateFeedback.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem actual_none_step choices k older i0 s0 i1 s1 i2 s2 tokens origin dut_events ref_events
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (current:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)op:
 Q.history choices k s0 tokens origin dut_events ref_events ->
 List.In op[::6;7] ->D.pattern op(Store.acc 14936%num(A.lane_store current)) ->
 S.choice_10205(A.lane_store current)=None ->R.relation before middle ->R.relation middle current.
Proof.
 move=>History Immediate Pattern NoneChoice IH.
 have Class:List.In op D.operations.
 { destruct Immediate as[Same|[Same|Impossible]];try contradiction;subst op;cbn[D.operations List.In];tauto. }
 have[Valid _]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction current op Class Pattern.
 have[BeforeClear MiddleClear]:=CSRResetBubbles.CSRResetBubbles.valid_requires_two_clear_resets choices _ _ _ _ _ _ _ _ _ _ before middle current Valid.
 have DutHold:Store.acc 41911%num(C.next_registers(V.view_state before))=C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store before)).
 { case Write:(is_zero(Store.acc 43903%num(A.lane_store before))).
   - by rewrite(MisaActualWrite.MisaActualWrite.actual_update before BeforeClear)Write.
   - have[_ Neutral]:=MisaImmediateNoneNeutral.MisaImmediateNoneNeutral.actual_none_neutral choices k older i0 s0 i1 s1 i2 s2 tokens origin dut_events ref_events before middle current op History Write Immediate Pattern.
     exact(proj1(Neutral NoneChoice)). }
 have RefHold:Store.acc 9848%num(A.lane_store current)=C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store current)).
 { rewrite(S.actual_output_payload current)NoneChoice.
   change(C.fit(Fuint 64)(Store.acc 14662%num(A.lane_store current))=C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store current))).
   by rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_old current)P.fit_idempotent. }
 unfold R.relation,R.expected.
 rewrite(R.reference_next_output current)MiddleClear.
 case Reset:(is_zero(Store.acc 41544%num(A.lane_store current)));last reflexivity.
 rewrite RefHold(O.adjacent_reference choices _ _ _ _ _ _ _ middle current)IH /R.expected MiddleClear BeforeClear
  (MisaResetOverwriteAnchors.MisaResetOverwriteAnchors.adjacent_dut choices _ _ _ _ _ _ _ before middle)DutHold !P.fit_idempotent.
 reflexivity.
Qed.
Print Assumptions actual_none_step.
End MisaImmediateNoneLagStep.
