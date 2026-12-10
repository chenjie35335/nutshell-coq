From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MstatusObservationBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone LoExpressionFacts.
Module MstatusObservation.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma wire_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In (id,Fuint 64) MstatusObservationBindings.MstatusObservationBindings.wires ->
 TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=MstatusObservationBindings.MstatusObservationBindings.canonical_wires.
 unfold MstatusObservationBindings.MstatusObservationBindings.checked_wires in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 move/eqP:Found=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id (Fuint 64) Found).
Qed.
Theorem actual_delay_observed {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8525%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have N42026:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (42026%num) _ ltac:(apply MstatusObservationBindings.MstatusObservationBindings.pending;unfold MstatusObservationBindings.MstatusObservationBindings.statements;do 0 right;left;reflexivity).
 have [_ E42026]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (42026%num) _ N42026 Logic.eq_refl.
 change (Store.acc (42026%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (41902%num) te) (Store.acc (41902%num) store)) in E42026.
 rewrite (wire_type view (41902%num) ltac:(unfold MstatusObservationBindings.MstatusObservationBindings.wires;do 0 right;left;reflexivity)) in E42026.
 have E41655:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (41655%num) (42026%num) 64 ltac:(apply MstatusObservationBindings.MstatusObservationBindings.pending;unfold MstatusObservationBindings.MstatusObservationBindings.statements;do 1 right;left;reflexivity) (wire_type view (41655%num) ltac:(unfold MstatusObservationBindings.MstatusObservationBindings.wires;do 1 right;left;reflexivity)).
 have E8248:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8248%num) (41655%num) 64 ltac:(apply MstatusObservationBindings.MstatusObservationBindings.pending;unfold MstatusObservationBindings.MstatusObservationBindings.statements;do 2 right;left;reflexivity) (wire_type view (8248%num) ltac:(unfold MstatusObservationBindings.MstatusObservationBindings.wires;do 2 right;left;reflexivity)).
 have N7749:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (7749%num) _ ltac:(apply MstatusObservationBindings.MstatusObservationBindings.pending;unfold MstatusObservationBindings.MstatusObservationBindings.statements;do 3 right;left;reflexivity).
 have [_ E7749]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (7749%num) _ N7749 Logic.eq_refl.
 change (Store.acc (7749%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (8248%num) te) (Store.acc (8248%num) store)) in E7749.
 rewrite (wire_type view (8248%num) ltac:(unfold MstatusObservationBindings.MstatusObservationBindings.wires;do 2 right;left;reflexivity)) in E7749.
 have E7750:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (7750%num) (7749%num) 64 ltac:(apply MstatusObservationBindings.MstatusObservationBindings.pending;unfold MstatusObservationBindings.MstatusObservationBindings.statements;do 4 right;left;reflexivity) (wire_type view (7750%num) ltac:(unfold MstatusObservationBindings.MstatusObservationBindings.wires;do 3 right;left;reflexivity)).
 have N8524:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8524%num) _ ltac:(apply MstatusObservationBindings.MstatusObservationBindings.pending;unfold MstatusObservationBindings.MstatusObservationBindings.statements;do 5 right;left;reflexivity).
 have [_ E8524]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (8524%num) _ N8524 Logic.eq_refl.
 change (Store.acc (8524%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (7750%num) te) (Store.acc (7750%num) store)) in E8524.
 rewrite (wire_type view (7750%num) ltac:(unfold MstatusObservationBindings.MstatusObservationBindings.wires;do 3 right;left;reflexivity)) in E8524.
 have E8525:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8525%num) (8524%num) 64 ltac:(apply MstatusObservationBindings.MstatusObservationBindings.pending;unfold MstatusObservationBindings.MstatusObservationBindings.statements;do 6 right;left;reflexivity) (wire_type view (8525%num) ltac:(unfold MstatusObservationBindings.MstatusObservationBindings.wires;do 4 right;left;reflexivity)).
 rewrite E8525 E8524 E7750 E7749 E8248 E41655 E42026 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Theorem actual_reference_observed {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8957%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9838%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 exact (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8957%num) (9838%num) 64
 ltac:(apply MstatusObservationBindings.MstatusObservationBindings.pending;unfold MstatusObservationBindings.MstatusObservationBindings.statements;do 7 right;left;reflexivity)
 (wire_type view (8957%num) ltac:(unfold MstatusObservationBindings.MstatusObservationBindings.wires;do 6 right;left;reflexivity))).
Qed.
Theorem actual_predicate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 let store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view) in
 Store.acc (8694%num) store=[::LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41902%num) store)==LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9838%num) store)].
Proof.
 cbn zeta. pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8694%num) _
 ltac:(apply MstatusObservationBindings.MstatusObservationBindings.pending;unfold MstatusObservationBindings.MstatusObservationBindings.statements;do 8 right;left;reflexivity).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (8694%num) _ Node Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite (wire_type view (8525%num) ltac:(unfold MstatusObservationBindings.MstatusObservationBindings.wires;do 4 right;left;reflexivity))
 (wire_type view (8957%num) ltac:(unfold MstatusObservationBindings.MstatusObservationBindings.wires;do 6 right;left;reflexivity)) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref
 (actual_delay_observed view) (actual_reference_observed view) in Value.
 have A:size (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41902%num) store))= 64 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have D:size (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9838%num) store))= 64 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in Value. rewrite A D maxnn subnn !zext0 in Value.
 exact Value.
Qed.
Print Assumptions actual_delay_observed.
Print Assumptions actual_reference_observed.
Print Assumptions actual_predicate.
End MstatusObservation.
