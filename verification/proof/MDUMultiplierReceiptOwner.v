From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXWBCheckerTokenStep MDUResetCountdownHistory MDUMultiplierRequestGhost MDUMultiplierRequestValidity MDUMultiplierReceiptWindow MDUMultiplierReceiptFiveViews MDURequestControl.
Module MDUMultiplierReceiptOwner.
Theorem stage3_same_owner choices k states tokens stores pipe previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices k states tokens stores pipe ->
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe=Some req ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req).
Proof.
 move=>History Slot Active.
 have Window:=MDUMultiplierReceiptWindow.MDUMultiplierReceiptWindow.stage3_window choices k states tokens stores pipe History req Slot.
 destruct Window as[cycle older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 tokens0 stores0 pipe0 v0 v1 v2 v3 v4 Prefix Birth E1 E2 E3 E4].
 have CurrentActive:is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store v4))=false by rewrite(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v4 view).
 have Facts:=proj2 Birth. destruct Facts as[Cycle[Launch[LaunchSlot[At[Flags[Accepted[Left Right]]]]]]].
 rewrite Launch in Accepted.
 have[owner[Start Finish]]:=MDUMultiplierReceiptFiveViews.MDUMultiplierReceiptFiveViews.same_owner choices cycle older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 tokens0 stores0 v0 v1 v2 v3 v4
 (MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.projects choices cycle s0 tokens0 stores0 pipe0 Prefix)E1 E2 E3 E4 Accepted CurrentActive.
 rewrite LaunchSlot in Start. inversion Start. subst owner. exact Finish.
Qed.
Theorem actual_output_same_owner choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists req,k=(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.birth_cycle req).+4 /\
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req /\
 stores(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req).
Proof.
 move=>History Output Request. have[pipe Ghost]:=MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.from_origin choices k states tokens stores History.
 have[_[_[_ Q3]]]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_valid choices k states tokens stores pipe Ghost _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 rewrite(MDURequestControl.MDURequestControl.multiplier_valid_output view)Q3 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.fit_bit in Output.
 destruct(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.stage3 pipe)as[req|]eqn:Slot;last discriminate Output.
 have Member:List.In(Some req)(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries pipe).
 { unfold MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries. right;right;right;left. exact Slot. }
 have[Born At]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_sources choices k states tokens stores pipe Ghost req Member.
 have[_[_[_ Age]]]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_ages choices k states tokens stores pipe Ghost.
 exists req. exact(conj(Age req Slot)(conj Born(conj At(stage3_same_owner choices k states tokens stores pipe previous inputs view req Ghost Slot Request)))).
Qed.
Print Assumptions stage3_same_owner.
Print Assumptions actual_output_same_owner.
End MDUMultiplierReceiptOwner.
