From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerRequestGhost MDUDividerRequestOwner MDUSharedFunction EXFunctionHistoryRaw.
Module MDUDividerFunctionTransport.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Lemma born_current_function choices cycle states tokens stores previous inputs
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)req:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 G.born choices req ->stores(G.request_owner req)=Some(G.issue req) ->T.ex_token tokens=Some(G.request_owner req) ->
 Store.acc 41547%num(G.launch req)=Store.acc 41547%num(L.lane_store dut).
Proof.
 move=>History Born At Slot.
 destruct Born as[birth[launch_states[launch_tokens[launch_stores[launch_previous[launch_inputs[launch_view[LaunchHistory Facts]]]]]]]].
 destruct Facts as[Cycle[Launch[LaunchSlot[LaunchAt Rest]]]].
 have Current:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle states tokens stores History _(V.view_root dut)_ Slot.
 have Earlier:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices birth launch_states launch_tokens launch_stores LaunchHistory _(V.view_root launch_view)_ LaunchSlot.
 rewrite At in Current. rewrite LaunchAt in Earlier.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Current,Earlier.
 by rewrite Launch(MDUSharedFunction.MDUSharedFunction.actual_function launch_view)(MDUSharedFunction.MDUSharedFunction.actual_function dut)Current Earlier.
Qed.
Theorem same_receipt_function choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(G.launch req)=Store.acc 41547%num(L.lane_store view).
Proof.
 move=>Ghost Current.
 have History:=G.projects choices k states tokens stores current Ghost.
 have[Born At]:=G.history_sources choices k states tokens stores current Ghost req Current.
 have[Slot Rest]:=MDUDividerRequestOwner.MDUDividerRequestOwner.history_owner choices k states tokens stores current Ghost previous inputs view req Current.
 exact(born_current_function choices k states tokens stores previous inputs view req History Born At Slot).
Qed.
Print Assumptions born_current_function.
Print Assumptions same_receipt_function.
End MDUDividerFunctionTransport.
