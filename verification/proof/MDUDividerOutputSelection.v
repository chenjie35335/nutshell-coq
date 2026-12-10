From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory MDUDividerInputBindings MDUDividerControlBindings MDUDividerControlActual MDUDividerStateHistory MDUMultiplierOutputSelection MDUMultiplierIsDivRegister ParameterizedRFTransitionCone LoExpressionFacts.
Module MDUDividerOutputSelection.
Ltac common_member:=cbn[MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto.
Ltac common_id:=cbn[MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.ids MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.base_ids List.In];tauto.
Theorem input_port {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44392%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44391%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - apply MDUDividerControlBindings.MDUDividerControlBindings.pending. cbn[MDUDividerControlBindings.MDUDividerControlBindings.statements List.In];tauto.
 - apply MDUDividerControlActual.MDUDividerControlActual.field_type. cbn[MDUDividerControlActual.MDUDividerControlActual.fields List.In];tauto.
Qed.
Theorem input_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44391%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44391%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44391%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41551%num)(@Eref VarOrder.T 44382%num))
 ltac:(apply MDUDividerInputBindings.MDUDividerInputBindings.pending;cbn[MDUDividerInputBindings.MDUDividerInputBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.field_type view 41551%num ltac:(common_id))
 (MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.field_type view 44382%num ltac:(common_id))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc 44391%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(zext 0(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(zext 0(Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))in Value.
 by rewrite !zext0 in Value.
Qed.
Theorem input_active_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 44392%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active. have[req ReqFit]:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.bit_of_fit(Store.acc 41550%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Req:Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::req] by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.request_port view)ReqFit.
 have[div Div]:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.div_bit view.
 rewrite(input_port view)(input_value view)Req Div in Active.
 destruct req,div;try discriminate Active. exact(conj Req Div).
Qed.
Theorem output_from_selector_true {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44421%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Selector. have Mux:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.mux_value view 44407%num 44421%num 44420%num 44412%num ltac:(common_member)ltac:(common_id)ltac:(common_id).
 by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.output_port view)Mux Selector ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem accepted_fields choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 44423%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>History Active. have State:=MDUDividerStateHistory.MDUDividerStateHistory.new_request_idle choices k states tokens stores previous inputs view History Active.
 have[valid[terminal[reset[V[T[R[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view 0 Logic.eq_refl State.
 rewrite New in Active. destruct valid;last discriminate Active.
 have InputActive:is_zero(Store.acc 44392%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite V.
 have[Req Div]:=input_active_fields view InputActive. exact(conj Req(conj Div(conj Ready Out))).
Qed.
Theorem accepted_output_selected choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>History Active. have[Req[Div[Ready Out]]]:=accepted_fields choices k states tokens stores previous inputs view History Active.
 have ReadyNode:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.mux_value view 44408%num 44382%num 44423%num 44422%num ltac:(common_member)ltac:(common_id)ltac:(common_id).
 have UnitReady:Store.acc 44409%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.unit_ready_port view)ReadyNode Div Ready.
 have FireNode:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.band_value view 44424%num 44409%num 41551%num ltac:(common_member)ltac:(common_id)ltac:(common_id).
 have Fire:Store.acc 44424%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by rewrite FireNode UnitReady Req.
 have SelectorNode:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.mux_value view 44421%num 44424%num 44382%num 44383%num ltac:(common_member)ltac:(common_id)ltac:(common_id).
 have Selector:Store.acc 44421%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by rewrite SelectorNode Fire Div.
 by rewrite(output_from_selector_true view Selector)Out.
Qed.
Theorem two_true_output_selected {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 44383%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Div Previous. have SelectorNode:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.mux_value view 44421%num 44424%num 44382%num 44383%num ltac:(common_member)ltac:(common_id)ltac:(common_id).
 apply output_from_selector_true. rewrite SelectorNode Div Previous.
 by destruct(is_zero(Store.acc 44424%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Print Assumptions input_active_fields.
Print Assumptions accepted_fields.
Print Assumptions accepted_output_selected.
Print Assumptions two_true_output_selected.
End MDUDividerOutputSelection.
