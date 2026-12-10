From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require JALRSelectedWritebackDirectBefore ReferenceJALRDestination JumpSelectedThreeViewLink.
Module JALRNormalWritebackPCFields.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Theorem actual_fields choices k older i0 s0 i1 s1 tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores)
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 T.checker_token(T.advance_tokens k(L.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc 32893%num(L.lane_store after))=false ->
 Store.acc 7879%num(L.lane_store before)=from_nat 3 0 ->
 Store.acc 8029%num(L.lane_store before)=[::true] /\
 Store.acc 8027%num(L.lane_store before)=Store.acc 15936%num(L.lane_store after) /\
 Store.acc 8025%num(L.lane_store before)=low 64(LoFirrtl.addB_ext(Store.acc 8601%num(L.lane_store after))(from_nat 3 4)) /\
 (Store.acc 8025%num(L.lane_store before)=Store.acc 33007%num(L.lane_store after) <->
 low 64(Store.acc 8601%num(L.lane_store after))=low 64(Store.acc 14718%num(L.lane_store after))).
Proof.
 move=>Evaluate Slot Active Unit.
 have Views:=JALRSelectedWritebackDirectBefore.JALRSelectedWritebackDirectBefore.same_owner_selected_jump_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot Active Unit.
 destruct Views as[issue[cycle[previous[a0[t0[a1[slots[origin[ex[mid Facts]]]]]]]]]].
 destruct Facts as[EvalMiddle[SameBefore[Cycle[At[Past[PastAt[EXSlot[MidHistory[WBSlot Controls]]]]]]]]].
 have[FU[RD[WEN Data]]]:=Controls Logic.I.
 split;first exact WEN.
 split.
 - rewrite(ReferenceJALRDestination.ReferenceJALRDestination.actual_field after Active). exact RD.
 - subst k.
   have[Link Compatible]:=JumpSelectedThreeViewLink.JumpSelectedThreeViewLink.actual_selected_link choices cycle previous a0 t0 a1 s0 i1 s1 slots origin ex mid after owner ReferenceJumpLinkArithmetic.ReferenceJumpLinkArithmetic.JALR Past EvalMiddle EXSlot Active FU.
   have Stores:L.lane_store before=L.lane_store mid by unfold L.lane_store;rewrite SameBefore.
   split;rewrite Stores;[exact Link|exact Compatible].
Qed.
Print Assumptions actual_fields.
End JALRNormalWritebackPCFields.
