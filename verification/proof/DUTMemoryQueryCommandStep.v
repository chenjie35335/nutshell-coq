From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryQueryCommandFlowBindings DUTMemoryQueryCommandCarry.
From NutProof Require DUTMemoryBusyQuerySnapshotHold DUTLSUWaitingReportHold DUTMemoryRequestReportCapture.
Module DUTMemoryQueryCommandStep.
Lemma drive_shape l:DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_body l=@Eref VarOrder.T(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.next_node l).
Proof. destruct l;reflexivity. Qed.
Theorem clocked_hold {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)l:
 Store.acc(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.gate l)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg l)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.width l))(Store.acc(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Gate.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.next_node l)(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.body l)(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.node_member l).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.next_node l)(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.body l)Node(erefl true).
 unfold DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.body in Value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.data_type view l)(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.reg_type view l)!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Gate in Value.
 cbn in Value. rewrite ?Nat.max_id -?subnE ?subnn ?zext0 in Value.
 have[word[Driver Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.width l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.clock l)
 (DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.decl_prefix l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.decl_suffix l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_prefix l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_suffix l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_body l)
 (DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.decl_split l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_split l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg_member l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.decl_before l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.decl_after l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_after l).
 have Free:LoFormalExpr.LoFormalExpr.invalid_free(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_body l)=true by destruct l.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_body l)choices phase [::](LoFormalExpr.LoFormalExpr.ConnectionBody(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg l))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Free)in Driver.
 rewrite drive_shape ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Driver.
 have Same:=Some_inj Driver. rewrite -Same in Next.
 rewrite Next Value ?maxnn. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Theorem next_value {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)l:
 Store.acc(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg l)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.width l))(if is_zero(Store.acc(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.gate l)(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.data l)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.next_node l)(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.body l)(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.node_member l).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.next_node l)(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.body l)Node(erefl true).
 unfold DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.body in Value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.data_type view l)(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.reg_type view l)!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn in Value. rewrite ?Nat.max_id -?subnE ?subnn ?zext0 in Value.
 have[word[Driver Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.width l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.clock l)
 (DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.decl_prefix l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.decl_suffix l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_prefix l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_suffix l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_body l)
 (DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.decl_split l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_split l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg_member l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.decl_before l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.decl_after l)(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_after l).
 have Free:LoFormalExpr.LoFormalExpr.invalid_free(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_body l)=true by destruct l.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.drive_body l)choices phase [::](LoFormalExpr.LoFormalExpr.ConnectionBody(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg l))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Free)in Driver.
 rewrite drive_shape ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Driver.
 have Same:=Some_inj Driver. rewrite -Same in Next.
 rewrite Next Value ?maxnn.
 case:(is_zero(Store.acc(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.gate l)(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Theorem current_hold choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)l:
 Store.acc(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.gate l)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Gate.
 rewrite(DUTMemoryQueryCommandCarry.DUTMemoryQueryCommandCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after l)(clocked_hold view l Gate).
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _(DUTMemoryQueryCommandCarry.DUTMemoryQueryCommandCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view l)).
Qed.
Theorem alias_command {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 3619%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 3560%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 apply(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3619%num 3560%num 4(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.statement_by_index 1(erefl true))).
 apply DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.wire_type;cbn[DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.wires List.In];tauto.
Qed.
Theorem actual_data_command {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 exists b,Store.acc 100%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.command b.
Proof.
 have[b Form]:=DUTMemoryRequestReportCapture.DUTMemoryRequestReportCapture.command_form view.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 100%num 99%num 4(DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.statement_by_index 2(erefl true))ltac:(apply DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.wire_type;cbn[DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.wires List.In];tauto).
 exists b. rewrite Alias Form. destruct b;reflexivity.
Qed.
Theorem next_command_form {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)b:
 Store.acc 3560%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.command b ->
 exists next,Store.acc 3560%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.command next.
Proof.
 move=>Old. have[next New]:=actual_data_command view.
 have Value:=next_value view DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.Command.
 cbn[DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.reg DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.width DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.gate DUTMemoryQueryCommandFlowBindings.DUTMemoryQueryCommandFlowBindings.data]in Value.
 rewrite Old New in Value.
 case Gate:(is_zero(Store.acc 3726%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value.
 - exists b. rewrite Value. destruct b;reflexivity.
 - exists next. rewrite Value. destruct next;reflexivity.
Qed.
Theorem busy_port_holds choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 3619%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3619%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Busy.
 have Request:=DUTLSUWaitingReportHold.DUTLSUWaitingReportHold.waiting_no_request view Busy.
 have[Entries Gate]:=DUTMemoryBusyQuerySnapshotHold.DUTMemoryBusyQuerySnapshotHold.no_request_blocks_snapshots view Request.
 have Held:=current_hold choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before view after DUTMemoryQueryCommandBindings.DUTMemoryQueryCommandBindings.Command Gate.
 by rewrite(alias_command after)(alias_command view)Held.
Qed.
Print Assumptions next_command_form.
Print Assumptions busy_port_holds.
Print Assumptions current_hold.
End DUTMemoryQueryCommandStep.
