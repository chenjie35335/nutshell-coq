From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ReferenceAddPathTypeMembers.
From NutProof Require FetchQueueSelection FetchQueueFields QueuePacketWriteSemantics ReferenceImmediateMuxSemantics.
Module FetchQueueReadView.
Definition alias field : VarOrder.T := if field==0 then 47772%num else 47771%num.
Definition wire field : VarOrder.T := if field==0 then 46567%num else 46565%num.
Definition port field : VarOrder.T := if field==0 then 46568%num else 46566%num.
Definition position field := if field==0 then 14617 else 14618.
Theorem actual_read {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field slot:
 field<2 ->slot<4 ->
 Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 slot ->
 Store.acc(port field)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint(FetchQueueSelectionBindings.FetchQueueSelectionBindings.width field))(Store.acc(FetchQueueSelectionBindings.FetchQueueSelectionBindings.source field slot)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intros Field Slot Index.
 have FieldMember:List.In field FetchQueueSelectionBindings.FetchQueueSelectionBindings.fields.
 { destruct field as[|[|field]];try (change(field<0=true)in Field;rewrite ltn0 in Field;discriminate);cbn[FetchQueueSelectionBindings.FetchQueueSelectionBindings.fields iota List.In];tauto. }
 have [SelectedType Selected]:=FetchQueueSelection.FetchQueueSelection.selected_field view field slot FieldMember Slot Index.
 have Row:reference_type_position_statement(Nat.div(position field)128,Nat.modulo(position field)128)=@Snode VarOrder.T(alias field)(@Eref VarOrder.T(FetchQueueSelectionBindings.FetchQueueSelectionBindings.output field)).
 { destruct field as[|[|field]];try (change(field<0=true)in Field;rewrite ltn0 in Field;discriminate);reflexivity. }
 have Valid:ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position(Nat.div(position field)128,Nat.modulo(position field)128)=true.
 { destruct field as[|[|field]];try (change(field<0=true)in Field;rewrite ltn0 in Field;discriminate);reflexivity. }
 have Equation:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view _ _ _ Row Valid.
 have [_ Alias]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.ref_node choices phase [::] _ _ _ _ _ SelectedType Equation.
 have WT:TE.vtyp(wire field)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(FetchQueueSelectionBindings.FetchQueueSelectionBindings.width field).
 { apply FetchQueueFields.FetchQueueFields.field_type. destruct field as[|[|field]];try (change(field<0=true)in Field;rewrite ltn0 in Field;discriminate);vm_compute;tauto. }
 have PT:TE.vtyp(port field)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(FetchQueueSelectionBindings.FetchQueueSelectionBindings.width field).
 { apply FetchQueueFields.FetchQueueFields.field_type. destruct field as[|[|field]];try (change(field<0=true)in Field;rewrite ltn0 in Field;discriminate);vm_compute;tauto. }
 have WP:List.In(@Sfcnct VarOrder.T(wire field)(@Eref VarOrder.T(alias field)))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { destruct field as[|[|field]];try (change(field<0=true)in Field;rewrite ltn0 in Field;discriminate);eapply FetchQueueFields.FetchQueueFields.connection_pending;cbn[FetchQueueFields.FetchQueueFields.connections wire alias List.In];tauto. }
 have PP:List.In(@Sfcnct VarOrder.T(port field)(@Eref VarOrder.T(wire field)))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { destruct field as[|[|field]];try (change(field<0=true)in Field;rewrite ltn0 in Field;discriminate);eapply FetchQueueFields.FetchQueueFields.connection_pending;cbn[FetchQueueFields.FetchQueueFields.connections port wire List.In];tauto. }
 have Wire:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view _ _ _ WP WT.
 have Port:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view _ _ _ PP PT.
 rewrite Port Wire Alias Selected !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions actual_read.
End FetchQueueReadView.
