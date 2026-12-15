From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require AUIPCSelectedWritebackDirectBefore AUIPCThreeViewFunctionFromWB AUIPCExactPCCompatibility RFPhaseAUIPCWritebackLocalStep ReferenceAUIPCDestination JumpPCRFJointFrontier PipelineResetCoherence.
Module AUIPCJointFrontierRFStep.









Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem normal_rf_step choices k older i0 s0 i1 s1 tokens stores events owner
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 ledger_history choices k s0 tokens stores events ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc 33911%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 ->NutProof.JumpPCRFJointFrontier.JumpPCRFJointFrontier.joint before tokens ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>Ledger Evaluate Slot Active Reset Unit[Previous Frontier].
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[issue[cycle[previous[a0[t0[a1[slots[origin[ex[mid[EvalMiddle[SameBefore[Cycle[At[Past[PastAt[EXSlot[MidHistory[WBSlot Controls]]]]]]]]]]]]]]]]]]]:=AUIPCSelectedWritebackDirectBefore.AUIPCSelectedWritebackDirectBefore.same_owner_selected_auipc_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot Active.
 subst k.
 have SameStore:NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store mid by unfold NutProof.ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 have MidFU:Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store mid)=from_nat 3 0 by rewrite -SameStore.
 have Function:=AUIPCThreeViewFunctionFromWB.AUIPCThreeViewFunctionFromWB.actual_function choices cycle t0 slots origin previous a0 a1 s0 i1 s1 ex mid after owner Past EXSlot Active MidFU.
 have[FU[RD[Write Data]]]:=Controls Function.
 have[_[_ Criterion]]:=AUIPCExactPCCompatibility.AUIPCExactPCCompatibility.selected_result_iff_pc choices cycle previous a0 t0 a1 s0 i1 s1 slots origin ex mid after owner Past EvalMiddle EXSlot Active FU.
 have[_ ResetAlias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 before.
 have BeforeSlot:=Slot.
 change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in BeforeSlot.
 rewrite ResetAlias in BeforeSlot.
 have BeforeReset:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
 { case Clear:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))in BeforeSlot;first by rewrite ?Clear. discriminate BeforeSlot. }
 rewrite BeforeReset in BeforeSlot.
 have PC:=NutProof.JumpPCRFJointFrontier.JumpPCRFJointFrontier.consume_pc choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle cycle.+1)(firrtl.LoFormalExpr.LoFormalExpr.Cycle cycle.+2)older i0 s0 i1 s1 tokens owner before after Frontier BeforeSlot.
 have Equal:=proj2 Criterion PC.
 have ActualData:Store.acc 8025%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 33976%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
 { rewrite -Equal -SameStore Data NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity. }
 have ActualRD:Store.acc 8027%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after).
 { by rewrite RD(ReferenceAUIPCDestination.ReferenceAUIPCDestination.actual_field after Active). }
 exact(RFPhaseAUIPCWritebackLocalStep.RFPhaseAUIPCWritebackLocalStep.add_step choices cycle.+1 older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Active Reset Previous Write ActualRD ActualData).
Qed.
Print Assumptions normal_rf_step.
End AUIPCJointFrontierRFStep.
