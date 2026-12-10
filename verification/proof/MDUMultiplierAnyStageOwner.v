From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXWBCheckerTokenStep MDUResetCountdownHistory MDUMultiplierRequestGhost MDUMultiplierReceiptPrefixViews MDUMultiplierReceiptOwner.
Module MDUMultiplierAnyStageOwner.
Local Opaque NutCoreModel.lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem stage0_same_owner choices k states tokens stores pipe previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices k states tokens stores pipe ->
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0 pipe=Some req ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req).
Proof.
 move=>History At Active.
 destruct History as[ii0 init0 ka0 ia0 sa0 first0 Init0 First0|k0 old0 a0 t0 c1 u1 tok0 map0 pipe0 ent0 v0 v1 Past0 Match0 Eval1];first discriminate At.
 cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0]in At.
 rewrite At in Match0.
 have CurrentActive:is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=false by rewrite(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v1 view).
 have Facts:=proj2 Match0. destruct Facts as[Cycle[Launch[LaunchSlot[At0[Flags[Accepted[Left Right]]]]]]]. rewrite Launch in Accepted.
 have[owner[Start Finish]]:=MDUMultiplierReceiptPrefixViews.MDUMultiplierReceiptPrefixViews.same_owner_1 choices k0 old0 a0 t0 c1 u1 tok0 map0 v0 v1(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.projects choices k0 t0 tok0 map0 pipe0 Past0)Eval1 Accepted CurrentActive.
 rewrite LaunchSlot in Start. inversion Start. subst owner. exact Finish.
Qed.
Print Assumptions stage0_same_owner.
Theorem stage1_same_owner choices k states tokens stores pipe previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices k states tokens stores pipe ->
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1 pipe=Some req ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req).
Proof.
 move=>History At Active.
 destruct History as[ii1 init1 ka1 ia1 sa1 first1 Init1 First1|k1 old1 a1 t1 c2 u2 tok1 map1 pipe1 ent1 b1 v2 Past1 Match1 Eval2];first discriminate At.
 cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1]in At.
 destruct Past1 as[ii0 init0 ka0 ia0 sa0 first0 Init0 First0|k0 old0 a0 t0 c1 u1 tok0 map0 pipe0 ent0 v0 v1 Past0 Match0 Eval1];first discriminate At.
 cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0]in At.
 rewrite At in Match0.
 rewrite(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store b1 v1).
 have CurrentActive:is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store v2))=false by rewrite(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v2 view).
 have Facts:=proj2 Match0. destruct Facts as[Cycle[Launch[LaunchSlot[At0[Flags[Accepted[Left Right]]]]]]]. rewrite Launch in Accepted.
 have[owner[Start Finish]]:=MDUMultiplierReceiptPrefixViews.MDUMultiplierReceiptPrefixViews.same_owner_2 choices k0 old0 a0 t0 c1 u1 c2 u2 tok0 map0 v0 v1 v2(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.projects choices k0 t0 tok0 map0 pipe0 Past0)Eval1 Eval2 Accepted CurrentActive.
 rewrite LaunchSlot in Start. inversion Start. subst owner. exact Finish.
Qed.
Print Assumptions stage1_same_owner.
Theorem stage2_same_owner choices k states tokens stores pipe previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices k states tokens stores pipe ->
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2 pipe=Some req ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req).
Proof.
 move=>History At Active.
 destruct History as[ii2 init2 ka2 ia2 sa2 first2 Init2 First2|k2 old2 a2 t2 c3 u3 tok2 map2 pipe2 ent2 b2 v3 Past2 Match2 Eval3];first discriminate At.
 cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage2]in At.
 destruct Past2 as[ii1 init1 ka1 ia1 sa1 first1 Init1 First1|k1 old1 a1 t1 c2 u2 tok1 map1 pipe1 ent1 b1 v2 Past1 Match1 Eval2];first discriminate At.
 cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage1]in At.
 destruct Past1 as[ii0 init0 ka0 ia0 sa0 first0 Init0 First0|k0 old0 a0 t0 c1 u1 tok0 map0 pipe0 ent0 v0 v1 Past0 Match0 Eval1];first discriminate At.
 cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.advance MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage0]in At.
 rewrite At in Match0.
 rewrite(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store b2 v2)(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store b1 v1).
 have CurrentActive:is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store v3))=false by rewrite(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v3 view).
 have Facts:=proj2 Match0. destruct Facts as[Cycle[Launch[LaunchSlot[At0[Flags[Accepted[Left Right]]]]]]]. rewrite Launch in Accepted.
 have[owner[Start Finish]]:=MDUMultiplierReceiptPrefixViews.MDUMultiplierReceiptPrefixViews.same_owner_3 choices k0 old0 a0 t0 c1 u1 c2 u2 c3 u3 tok0 map0 v0 v1 v2 v3(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.projects choices k0 t0 tok0 map0 pipe0 Past0)Eval1 Eval2 Eval3 Accepted CurrentActive.
 rewrite LaunchSlot in Start. inversion Start. subst owner. exact Finish.
Qed.
Print Assumptions stage2_same_owner.
Theorem member_same_owner choices k states tokens stores pipe previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices k states tokens stores pipe ->
 List.In(Some req)(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries pipe) ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req).
Proof.
 move=>H Member Active. cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries List.In]in Member.
 destruct Member as[A0|[A1|[A2|[A3|Bad]]]].
 - exact(stage0_same_owner choices k states tokens stores pipe previous inputs view req H A0 Active).
 - exact(stage1_same_owner choices k states tokens stores pipe previous inputs view req H A1 Active).
 - exact(stage2_same_owner choices k states tokens stores pipe previous inputs view req H A2 Active).
 - exact(MDUMultiplierReceiptOwner.MDUMultiplierReceiptOwner.stage3_same_owner choices k states tokens stores pipe previous inputs view req H A3 Active).
 - contradiction.
Qed.
Print Assumptions member_same_owner.
End MDUMultiplierAnyStageOwner.
