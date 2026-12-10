From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone MstatusPriorityBindings MstatusUpdateTypesBindings MstatusUpdateTypes MstatusObservation MstatusRegisterBindings MstatusRegisterStep.
Module MstatusPriorityUpdate.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Definition select64 (store:Store.t) (guard:VarOrder.T) (left right:bits) : bits :=
 LoCircuit.LoCircuit.fit (Fuint 64) (if is_zero (Store.acc guard store) then right else left).
Definition initial : bits := from_nat 64 6144.
Definition dut_data (store:Store.t) : bits := (select64 store (42680%num) (Store.acc (42679%num) store) (select64 store (42818%num) (Store.acc (42817%num) store) (select64 store (42916%num) (Store.acc (42918%num) store) (select64 store (43018%num) (Store.acc (43020%num) store) (select64 store (43890%num) (Store.acc (43889%num) store) (select64 store (43946%num) (Store.acc (43945%num) store) (Store.acc (41901%num) store))))))).
Definition reference_data (store:Store.t) : bits := (select64 store (9772%num) (select64 store (14810%num) (Store.acc (14814%num) store) (select64 store (15276%num) (Store.acc (15322%num) store) (select64 store (16207%num) (Store.acc (16253%num) store) (select64 store (17133%num) (Store.acc (17179%num) store) (select64 store (18066%num) (Store.acc (18112%num) store) (select64 store (18992%num) (Store.acc (19038%num) store) (select64 store (19917%num) (Store.acc (19942%num) store) (select64 store (20870%num) (select64 store (20883%num) (Store.acc (20885%num) store) (select64 store (21070%num) (select64 store (21080%num) (Store.acc (14665%num) store) (Store.acc (21082%num) store)) (Store.acc (14665%num) store))) (select64 store (21070%num) (select64 store (21080%num) (Store.acc (14665%num) store) (Store.acc (21082%num) store)) (Store.acc (14665%num) store)))))))))) (Store.acc (14665%num) store)).
Definition dut_next (store:Store.t) : bits := if is_zero (Store.acc (41544%num) store) then dut_data store else initial.
Definition reference_next (store:Store.t) : bits := if is_zero (Store.acc (8902%num) store) then reference_data store else initial.
Lemma select64_fit store guard left right : LoCircuit.LoCircuit.fit (Fuint 64) (select64 store guard left right)=select64 store guard left right.
Proof. unfold select64. exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _). Qed.
Lemma actual_mux64 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink guard left right :
 List.In (@Snode VarOrder.T sink (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Eref VarOrder.T left) (@Eref VarOrder.T right))) MstatusPriorityBindings.MstatusPriorityBindings.statements ->
 TE.vtyp left (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 -> TE.vtyp right (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 Store.acc sink (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 select64 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) guard
 (Store.acc left (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) (Store.acc right (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=>Member Left Right.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (MstatusPriorityBindings.MstatusPriorityBindings.pending _ Member).
 have [_ Saved]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ Node Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Saved.
 cbn [LoFirrtl.type_of_fexpr] in Saved. rewrite Left Right in Saved. rewrite !zext0 in Saved.
 unfold select64. case:(is_zero (Store.acc guard (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))) in Saved |- *; exact Saved.
Qed.
Theorem actual_dut_data {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41984%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=dut_data (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have E43888:=actual_mux64 view (43888%num) (43946%num) (43945%num) (41901%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 0 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (43945%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 5 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (41901%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 71 right;left;reflexivity)).
 have E43019:=actual_mux64 view (43019%num) (43890%num) (43889%num) (43888%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 1 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (43889%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 4 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (43888%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 6 right;left;reflexivity)).
 have E42917:=actual_mux64 view (42917%num) (43018%num) (43020%num) (43019%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 2 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (43020%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 3 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (43019%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 7 right;left;reflexivity)).
 have E42816:=actual_mux64 view (42816%num) (42916%num) (42918%num) (42917%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 3 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (42918%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 2 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (42917%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 8 right;left;reflexivity)).
 have E42678:=actual_mux64 view (42678%num) (42818%num) (42817%num) (42816%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 4 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (42817%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 1 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (42816%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 9 right;left;reflexivity)).
 have E41984:=actual_mux64 view (41984%num) (42680%num) (42679%num) (42678%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 5 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (42679%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 0 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (42678%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 10 right;left;reflexivity)).
 rewrite E41984 E42678 E42816 E42917 E43019 E43888. reflexivity.
Qed.
Theorem actual_reference_data {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (14575%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=reference_data (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have E21074:=actual_mux64 view (21074%num) (21080%num) (14665%num) (21082%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 6 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (14665%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 26 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (21082%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 27 right;left;reflexivity)).
 have E20875:=actual_mux64 view (20875%num) (21070%num) (21074%num) (14665%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 7 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (21074%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 28 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (14665%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 26 right;left;reflexivity)).
 have E20876:=actual_mux64 view (20876%num) (20883%num) (20885%num) (20875%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 8 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (20885%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 25 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (20875%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 29 right;left;reflexivity)).
 have E19941:=actual_mux64 view (19941%num) (20870%num) (20876%num) (20875%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 9 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (20876%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 30 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (20875%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 29 right;left;reflexivity)).
 have E19037:=actual_mux64 view (19037%num) (19917%num) (19942%num) (19941%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 10 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (19942%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 35 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (19941%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 31 right;left;reflexivity)).
 have E18111:=actual_mux64 view (18111%num) (18992%num) (19038%num) (19037%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 11 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (19038%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 41 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (19037%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 36 right;left;reflexivity)).
 have E17178:=actual_mux64 view (17178%num) (18066%num) (18112%num) (18111%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 12 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (18112%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 47 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (18111%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 42 right;left;reflexivity)).
 have E16252:=actual_mux64 view (16252%num) (17133%num) (17179%num) (17178%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 13 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (17179%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 52 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (17178%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 48 right;left;reflexivity)).
 have E15321:=actual_mux64 view (15321%num) (16207%num) (16253%num) (16252%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 14 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (16253%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 58 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (16252%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 53 right;left;reflexivity)).
 have E14813:=actual_mux64 view (14813%num) (15276%num) (15322%num) (15321%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 15 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (15322%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 64 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (15321%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 59 right;left;reflexivity)).
 have E14666:=actual_mux64 view (14666%num) (14810%num) (14814%num) (14813%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 16 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (14814%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 12 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (14813%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 65 right;left;reflexivity)).
 have E14575:=actual_mux64 view (14575%num) (9772%num) (14666%num) (14665%num) ltac:(unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 17 right;left;reflexivity) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (14666%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 66 right;left;reflexivity)) (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (14665%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 26 right;left;reflexivity)).
 rewrite E14575 E14666 E14813 E15321 E16252 E17178 E18111 E19037 E19941 E20876 E20875 E21074. reflexivity.
Qed.
Theorem actual_reference_output {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9838%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=reference_data (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (10200%num) _ ltac:(apply MstatusPriorityBindings.MstatusPriorityBindings.pending;unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 18 right;left;reflexivity).
 have [_ Alias]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (10200%num) _ Node Logic.eq_refl.
 change (Store.acc (10200%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (14575%num) te) (Store.acc (14575%num) store)) in Alias.
 rewrite (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (14575%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 67 right;left;reflexivity)) in Alias.
 have Wire:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9838%num) (10200%num) 64
 ltac:(apply MstatusPriorityBindings.MstatusPriorityBindings.pending;unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 21 right;left;reflexivity)
 (MstatusObservation.MstatusObservation.wire_type view (9838%num) ltac:(unfold MstatusObservationBindings.MstatusObservationBindings.wires;do 5 right;left;reflexivity)).
 rewrite Wire Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (actual_reference_data view).
 unfold reference_data at 1. exact (select64_fit _ _ _ _).
Qed.
Theorem actual_initial {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9839%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=initial.
Proof.
 pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (10143%num) _ ltac:(apply MstatusPriorityBindings.MstatusPriorityBindings.pending;unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 19 right;left;reflexivity).
 have [_ Constant]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (10143%num) _ Node0 Logic.eq_refl.
 change (Store.acc (10143%num) store=initial) in Constant.
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9839%num) _ ltac:(apply MstatusPriorityBindings.MstatusPriorityBindings.pending;unfold MstatusPriorityBindings.MstatusPriorityBindings.statements;do 20 right;left;reflexivity).
 have [_ Alias]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (9839%num) _ Node1 Logic.eq_refl.
 change (Store.acc (9839%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (10143%num) te) (Store.acc (10143%num) store)) in Alias.
 rewrite (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (10143%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 68 right;left;reflexivity)) Constant in Alias. exact Alias.
Qed.
Theorem actual_dut_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41901%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=dut_next (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 rewrite MstatusRegisterStep.MstatusRegisterStep.mstatus_dut_next.
 unfold MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_driver_body.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux. cbn [LoFirrtl.type_of_fexpr]. rewrite (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (41984%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 11 right;left;reflexivity)) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 unfold dut_next. case:(is_zero (Store.acc (41544%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))); last reflexivity.
 rewrite !zext0 (actual_dut_data view). unfold dut_data at 1. exact (select64_fit _ _ _ _).
Qed.
Theorem actual_reference_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9687%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=reference_next (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 rewrite MstatusRegisterStep.MstatusRegisterStep.mstatus_reference_next.
 unfold MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_driver_body.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux. cbn [LoFirrtl.type_of_fexpr]. rewrite (MstatusUpdateTypes.MstatusUpdateTypes.actual_uint64 view (9839%num) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64;do 69 right;left;reflexivity))
 (MstatusObservation.MstatusObservation.wire_type view (9838%num) ltac:(unfold MstatusObservationBindings.MstatusObservationBindings.wires;do 5 right;left;reflexivity))
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 (actual_reference_output view) (actual_initial view).
 unfold reference_next. case:(is_zero (Store.acc (8902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))); last reflexivity.
 unfold reference_data at 1. exact (select64_fit _ _ _ _).
Qed.
Print Assumptions actual_dut_data.
Print Assumptions actual_reference_output.
Print Assumptions actual_dut_next.
Print Assumptions actual_reference_next.
End MstatusPriorityUpdate.
