From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXWBCheckerTokenStep MDUDividerRequestGhost MDUDividerRequestValidity MDUDividerRequestOwner MDUDividerControlActual MDUDividerOutputSelection MDUMultiplierOutputSelection.
Module MDUDividerCompletionOwner.
Theorem unit_output_receipt choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->
 is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists req,current=Some req /\MDUDividerRequestGhost.MDUDividerRequestGhost.born choices req /\
 stores(MDUDividerRequestGhost.MDUDividerRequestGhost.request_owner req)=Some(MDUDividerRequestGhost.MDUDividerRequestGhost.issue req) /\
 Nat.lt(MDUDividerRequestGhost.MDUDividerRequestGhost.birth_cycle req)k /\
 MDUDividerRequestOwner.MDUDividerRequestOwner.owner_facts tokens(ActualRegisterLane.ActualRegisterLane.lane_store view)req.
Proof.
 move=>Ghost Output.
 have[s[Bound[State Occupied]]]:=MDUDividerRequestValidity.MDUDividerRequestValidity.history_phase choices k states tokens stores current Ghost previous inputs view.
 have[valid[terminal[reset[V[T[R[Ready[Out Tail]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view s Bound State.
 destruct current as[req|].
 - have[Born At]:=MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores(Some req)Ghost req Logic.eq_refl.
   have Age:=MDUDividerRequestGhost.MDUDividerRequestGhost.history_age choices k states tokens stores(Some req)Ghost req Logic.eq_refl.
   have Owner:=MDUDividerRequestOwner.MDUDividerRequestOwner.history_owner choices k states tokens stores(Some req)Ghost previous inputs view req Logic.eq_refl.
   exists req. exact(conj Logic.eq_refl(conj Born(conj At(conj Age Owner)))).
 - rewrite Out in Output. destruct s as[|[|[|[|[|s]]]]];try discriminate Bound;try discriminate Output;discriminate Occupied.
Qed.
Theorem divisor_request_input {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 44392%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Request Div. have[bit Fit]:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.bit_of_fit(Store.acc 41550%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Req:Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit]by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.request_port view)Fit.
 rewrite Req in Request. destruct bit;last discriminate Request.
 by rewrite(MDUDividerOutputSelection.MDUDividerOutputSelection.input_port view)(MDUDividerOutputSelection.MDUDividerOutputSelection.input_value view)Req Div.
Qed.
Theorem current_completed_route choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Ghost Request Div Output.
 have[s[Bound[State Occupied]]]:=MDUDividerRequestValidity.MDUDividerRequestValidity.history_phase choices k states tokens stores current Ghost previous inputs view.
 have[valid[terminal[reset[V[T[R[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view s Bound State.
 destruct current as[req|].
 - have[Slot[FU[Live[CurrentDiv[Previous Flush]]]]]:=MDUDividerRequestOwner.MDUDividerRequestOwner.history_owner choices k states tokens stores(Some req)Ghost previous inputs view req Logic.eq_refl.
   have Route:=MDUDividerOutputSelection.MDUDividerOutputSelection.two_true_output_selected view Div Previous. split;last exact Route.
   rewrite Route Out MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.fit_bit in Output. by rewrite Out.
 - have Zero:s=0.
   { destruct s as[|[|[|[|[|s]]]]];try discriminate Bound;try discriminate Occupied;reflexivity. }
   subst s. have Input:=divisor_request_input view Request Div. rewrite Input in V. inversion V;subst valid.
   have Active:is_zero(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite New.
   have Off:=MDUDividerOutputSelection.MDUDividerOutputSelection.accepted_output_selected choices k states tokens stores previous inputs view(MDUDividerRequestGhost.MDUDividerRequestGhost.projects choices k states tokens stores None Ghost)Active.
   rewrite Off in Output. discriminate Output.
Qed.
Theorem same_current_receipt choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists req,current=Some req /\MDUDividerRequestGhost.MDUDividerRequestGhost.born choices req /\
 stores(MDUDividerRequestGhost.MDUDividerRequestGhost.request_owner req)=Some(MDUDividerRequestGhost.MDUDividerRequestGhost.issue req) /\
 Nat.lt(MDUDividerRequestGhost.MDUDividerRequestGhost.birth_cycle req)k /\
 MDUDividerRequestOwner.MDUDividerRequestOwner.owner_facts tokens(ActualRegisterLane.ActualRegisterLane.lane_store view)req.
Proof.
 move=>Ghost Request Div Output. have[Active Route]:=current_completed_route choices k states tokens stores current previous inputs view Ghost Request Div Output.
 exact(unit_output_receipt choices k states tokens stores current previous inputs view Ghost Active).
Qed.
Print Assumptions unit_output_receipt.
Print Assumptions current_completed_route.
Print Assumptions same_current_receipt.
End MDUDividerCompletionOwner.
