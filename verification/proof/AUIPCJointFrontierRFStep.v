From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require AUIPCSelectedWritebackDirectBefore AUIPCThreeViewFunctionFromWB AUIPCExactPCCompatibility RFPhaseAUIPCWritebackLocalStep ReferenceAUIPCDestination JumpPCRFJointFrontier PipelineResetCoherence.
Module AUIPCJointFrontierRFStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module J:=JumpPCRFJointFrontier.JumpPCRFJointFrontier.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem normal_rf_step choices k older i0 s0 i1 s1 tokens stores events owner
 (before:V.edge_view choices(F.Cycle k)older i0 s0)(after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1):
 ledger_history choices k s0 tokens stores events ->
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 T.checker_token(T.advance_tokens k(A.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc 33911%num(A.lane_store after))=false ->is_zero(Store.acc 1297%num(A.lane_store after))=true ->
 Store.acc 7879%num(A.lane_store before)=from_nat 3 0 ->J.joint before tokens ->RF.state_relation(V.view_state after).
Proof.
 move=>Ledger Evaluate Slot Active Reset Unit[Previous Frontier].
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[issue[cycle[previous[a0[t0[a1[slots[origin[ex[mid[EvalMiddle[SameBefore[Cycle[At[Past[PastAt[EXSlot[MidHistory[WBSlot Controls]]]]]]]]]]]]]]]]]]]:=AUIPCSelectedWritebackDirectBefore.AUIPCSelectedWritebackDirectBefore.same_owner_selected_auipc_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot Active.
 subst k.
 have SameStore:A.lane_store before=A.lane_store mid by unfold A.lane_store;rewrite SameBefore.
 have MidFU:Store.acc 7879%num(A.lane_store mid)=from_nat 3 0 by rewrite -SameStore.
 have Function:=AUIPCThreeViewFunctionFromWB.AUIPCThreeViewFunctionFromWB.actual_function choices cycle t0 slots origin previous a0 a1 s0 i1 s1 ex mid after owner Past EXSlot Active MidFU.
 have[FU[RD[Write Data]]]:=Controls Function.
 have[_[_ Criterion]]:=AUIPCExactPCCompatibility.AUIPCExactPCCompatibility.selected_result_iff_pc choices cycle previous a0 t0 a1 s0 i1 s1 slots origin ex mid after owner Past EvalMiddle EXSlot Active FU.
 have[_ ResetAlias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle cycle.+1)older i0 s0 before.
 have BeforeSlot:=Slot.
 change((if is_zero(Store.acc 7922%num(A.lane_store before))then T.wb_token tokens else None)=Some owner)in BeforeSlot.
 rewrite ResetAlias in BeforeSlot.
 have BeforeReset:is_zero(Store.acc 1297%num(A.lane_store before))=true.
 { case Clear:(is_zero(Store.acc 1297%num(A.lane_store before)))in BeforeSlot;first by rewrite ?Clear. discriminate BeforeSlot. }
 rewrite BeforeReset in BeforeSlot.
 have PC:=J.consume_pc choices(F.Cycle cycle.+1)(F.Cycle cycle.+2)older i0 s0 i1 s1 tokens owner before after Frontier BeforeSlot.
 have Equal:=proj2 Criterion PC.
 have ActualData:Store.acc 8025%num(A.lane_store before)=C.fit(Fuint 64)(Store.acc 33976%num(A.lane_store after)).
 { rewrite -Equal -SameStore Data P.fit_idempotent. reflexivity. }
 have ActualRD:Store.acc 8027%num(A.lane_store before)=Store.acc 15936%num(A.lane_store after).
 { by rewrite RD(ReferenceAUIPCDestination.ReferenceAUIPCDestination.actual_field after Active). }
 exact(RFPhaseAUIPCWritebackLocalStep.RFPhaseAUIPCWritebackLocalStep.add_step choices cycle.+1 older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Active Reset Previous Write ActualRD ActualData).
Qed.
Print Assumptions normal_rf_step.
End AUIPCJointFrontierRFStep.
