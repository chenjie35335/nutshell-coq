From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require JALRRFWriteCompatibility JALRNormalWritebackPCFields ReferenceJALRDestination RFPhaseBitwiseWritebackStep ReferenceJumpLinkArithmetic.
Module JALRNormalRFCompatibility.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module Math:=MisaRFWriteCompatibility.MisaRFWriteCompatibility.
Module Comp:=JALRRFWriteCompatibility.JALRRFWriteCompatibility.
Module DM:=DUTRFSharedMetadata.DUTRFSharedMetadata.
Module RM:=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module RB:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* Exact compatibility CONCLUSION, not an environment assumption. A rejected
   reference target may still preserve RF when the actual link equals old rd. *)
Definition lane_condition before after p:=
 if P.rf_index p==to_nat(Store.acc 15936%num after)then
 if is_zero(Store.acc 32968%num after)then
 low 64(LoFirrtl.addB_ext(Store.acc 8601%num after)(from_nat 3 4))=Store.acc(P.rf_register p)before
 else low 64(Store.acc 8601%num after)=low 64(Store.acc 14718%num after)
 else True.
Theorem actual_lane_iff choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)p d:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 32893%num(A.lane_store after))=false ->
 Store.acc 7879%num(A.lane_store before)=from_nat 3 0 ->
 is_zero(Store.acc 1297%num(A.lane_store after))=true ->
 (is_zero(Store.acc 1297%num(A.lane_store before))=true ->RF.state_relation(V.view_state before)) ->
 List.In p DM.lanes ->List.In d RB.lanes ->P.rf_index p=RM.lane_index(RB.lane_reference d) ->
 (Store.acc(P.rf_register p)(A.lane_store after)=Store.acc(RM.current_register(RB.lane_reference d))(C.next_registers(V.view_state after)) <->
 lane_condition(A.lane_store before)(A.lane_store after)p).
Proof.
 move=>Evaluate Active Unit Reset IH DMember RMember Index.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[owner[Slot NoReset]]:=Comp.selected_owner_reset choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Active.
 have[WEN[RD[Data Compatible]]]:=JALRNormalWritebackPCFields.JALRNormalWritebackPCFields.actual_fields choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot Active Unit.
 have Equation:=Comp.actual_lane_iff choices k older i0 s0 i1 s1 tokens stores events Ledger before after p d Evaluate Active IH DMember RMember Index.
 have DWidth:size(Store.acc 8025%num(A.lane_store before))= 64 by rewrite Data size_low.
 have RWidth:size(Store.acc 33007%num(A.lane_store after))= 64 by rewrite(ReferenceJumpLinkArithmetic.ReferenceJumpLinkArithmetic.actual_value after ReferenceJumpLinkArithmetic.ReferenceJumpLinkArithmetic.JALR)size_low.
 have RLow:low 64(Store.acc 33007%num(A.lane_store after))=Store.acc 33007%num(A.lane_store after) by rewrite -RWidth low_size.
 have Width:size(Store.acc 15936%num(A.lane_store after))= 5 by rewrite(ReferenceJALRDestination.ReferenceJALRDestination.actual_field after Active)size_extract.
 have Match:=RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.destination_match _ (P.rf_index p)Width(RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.lane_bound p DMember).
 unfold Comp.lane_criterion,Comp.dut_selected,Comp.reference_selected in Equation.
 rewrite WEN RD Match Reset(P.fit_at_width 64 _ DWidth)RLow /= in Equation.
 unfold lane_condition.
 case Chosen:(P.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after))).
 - case Flag:(is_zero(Store.acc 32968%num(A.lane_store after))).
   + rewrite Chosen Flag /Math.compatible /= in Equation. rewrite -Data. exact Equation.
   + rewrite Chosen Flag /Math.compatible /= in Equation. rewrite Compatible in Equation. exact Equation.
 - rewrite Chosen andbF /Math.compatible /= in Equation. exact Equation.
Qed.
Print Assumptions actual_lane_iff.
End JALRNormalRFCompatibility.
