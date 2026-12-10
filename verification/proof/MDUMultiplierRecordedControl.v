From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXFunctionHistoryRaw EXFunctionFUHistory EXTokenHistoryValidity EXWBCheckerTokenStep EXValidFields EXValidBindings MDUSharedFunction MDULaunchOwner MDUMultiplierOutputOrigin MDUMultiplierRequestGhost MDUMultiplierOutputSelection.
Module MDUMultiplierRecordedControl.
Theorem slot_live choices k states tokens stores previous inputs owner
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>H Slot.
 have[Active _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens
 (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores H)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied,EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in Active. rewrite Slot in Active.
 have Ref:=EXValidFields.EXValidFields.control_reference view 8009%num 7680%num 1
 ltac:(cbn[EXValidBindings.EXValidBindings.control_equation_statements List.In];tauto)
 ltac:(cbn[EXValidBindings.EXValidBindings.control_frontier List.In];tauto).
 have[bit Word]:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.bit_of_fit(Store.acc 7680%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite Ref Word in Active. destruct bit;last discriminate Active. by rewrite Ref Word.
Qed.
Theorem recorded_control choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req ->
 stores(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req) ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 /\
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>H Born At Slot.
 destruct Born as[birth[launch_states[launch_tokens[launch_stores[launch_previous[launch_inputs[launch_view[LaunchHistory Facts]]]]]]]].
 destruct Facts as[Cycle[Launch[LaunchSlot[LaunchAt[Flags[Accepted[Left Right]]]]]]].
 rewrite Launch in Accepted.
 have LaunchFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices birth launch_states launch_tokens launch_stores LaunchHistory _(ActualFlatEdgeView.ActualFlatEdgeView.view_root launch_view)_(LaunchSlot).
 have CurrentFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices k states tokens stores H _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)_ Slot.
 rewrite LaunchAt in LaunchFU. rewrite At in CurrentFU.
 have[FU Live]:=MDULaunchOwner.MDULaunchOwner.active_input_live_fu launch_view(MDUMultiplierOutputOrigin.MDUMultiplierOutputOrigin.accepted_input_active launch_view Accepted).
 have CurrentFunction:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices k states tokens stores H _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)_ Slot.
 have LaunchFunction:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices birth launch_states launch_tokens launch_stores LaunchHistory _(ActualFlatEdgeView.ActualFlatEdgeView.view_root launch_view)_ LaunchSlot.
 rewrite At in CurrentFunction. rewrite LaunchAt in LaunchFunction.
 have SameFunction:Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store launch_view).
 { by rewrite(MDUSharedFunction.MDUSharedFunction.actual_function view)(MDUSharedFunction.MDUSharedFunction.actual_function launch_view)CurrentFunction LaunchFunction. }
 split.
 - rewrite CurrentFU -LaunchFU. exact FU.
 - split;first exact(slot_live choices k states tokens stores previous inputs _ view H Slot).
   rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.function_same_is_div view launch_view SameFunction).
   exact(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.accepted_is_mul launch_view Accepted).
Qed.
Print Assumptions slot_live.
Print Assumptions recorded_control.
End MDUMultiplierRecordedControl.
