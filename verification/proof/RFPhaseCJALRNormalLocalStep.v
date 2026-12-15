From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CJALRNormalWritebackPCFields RFPhaseCJALRWritebackLocalStep ReferenceCJumpArithmetic.
Module RFPhaseCJALRNormalLocalStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem normal_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc 26790%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 ->
 low 64(Store.acc 8601%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=low 64(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>Evaluate Slot Active Reset Unit Format Previous.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[Write[Destination[Link Compatible]]]:=CJALRNormalWritebackPCFields.CJALRNormalWritebackPCFields.actual_fields choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot Active Unit.
 have ExactData:=proj2 Compatible Format.
 have Width:size(Store.acc 26789%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=64 by rewrite(ReferenceCJumpArithmetic.ReferenceCJumpArithmetic.actual_link after)size_low.
 have Data:Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 26789%num(ActualRegisterLane.ActualRegisterLane.lane_store after)).
 { by rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width). }
 exact(RFPhaseCJALRWritebackLocalStep.RFPhaseCJALRWritebackLocalStep.add_step choices k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Active Reset Previous Write Destination Data).
Qed.
End RFPhaseCJALRNormalLocalStep.
