From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CJALRSelectedWritebackDirectBefore ReferenceJALDestination CJALRSelectedThreeViewLink.
Module CJALRNormalWritebackPCFields.
Theorem actual_fields choices k older i0 s0 i1 s1 tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc 26790%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 ->
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] /\
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 5 1 /\
 Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=low 64(LoFirrtl.addB_ext(Store.acc 8601%num(ActualRegisterLane.ActualRegisterLane.lane_store after))(from_nat 2 2)) /\
 (Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=Store.acc 26789%num(ActualRegisterLane.ActualRegisterLane.lane_store after) <->
 low 64(Store.acc 8601%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=low 64(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store after))).
Proof.
 move=>Evaluate Slot Active Unit.
 have Views:=CJALRSelectedWritebackDirectBefore.CJALRSelectedWritebackDirectBefore.same_owner_selected_jump_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot Active Unit.
 destruct Views as[issue[cycle[previous[a0[t0[a1[slots[origin[ex[mid Facts]]]]]]]]]].
 destruct Facts as[EvalMiddle[SameBefore[Cycle[At[Past[PastAt[EXSlot[MidHistory[WBSlot Controls]]]]]]]]].
 have[FU[RD[WEN Data]]]:=Controls Logic.I.
 split;first exact WEN.
 split.
 - exact RD.
 - subst k.
   have[Link Compatible]:=CJALRSelectedThreeViewLink.CJALRSelectedThreeViewLink.actual_selected_link choices cycle previous a0 t0 a1 s0 i1 s1 slots origin ex mid after owner Past EvalMiddle EXSlot Active FU.
   have Stores:ActualRegisterLane.ActualRegisterLane.lane_store before=ActualRegisterLane.ActualRegisterLane.lane_store mid by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
   split;rewrite Stores;[exact Link|exact Compatible].
Qed.
End CJALRNormalWritebackPCFields.
