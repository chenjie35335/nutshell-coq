From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane.
From NutTLBProtocol Require Import ProtocolBindings ProtocolTypes ProtocolConnections ProtocolIRead ProtocolIRegs.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane ProtocolIRegs.ProtocolIRegs.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Module ProtocolIEdge.
Definition response_ok s :=
 is_zero (Store.acc (5766%num) s) = true ->
 is_zero (Store.acc (5984%num) s) = false ->
 Store.acc (6000%num) s = [::false;true;false].
Definition recorded s :=
 Store.acc (5929%num) s = [::false] \/
 (Store.acc (5978%num) s = Store.acc (5976%num) s /\
 Store.acc (5981%num) s = zext 32 (Store.acc (5979%num) s) /\
 size (Store.acc (5979%num) s) = 32 /\
 Store.acc (5983%num) s = [::true]).
Theorem next_recorded {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) :
 response_ok (lane_store view) -> recorded (C.next_registers (view_state view)).
Proof.
 move=> Protocol.
 have T6000 : TE.vtyp (6000%num) (view_types view) = Fuint 3.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5747 : TE.vtyp (5747%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5789 : TE.vtyp (5789%num) (view_types view) = Fuint 32.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5784 : TE.vtyp (5784%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5749 : TE.vtyp (5749%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have N6719 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6719%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (6000%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6744 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6744%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (6000%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6761 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6761%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (6000%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5984 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5984%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5784%num)) (@Eref VarOrder.T (5749%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6796 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6796%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5784%num)) (@Eref VarOrder.T (5749%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6727 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6727%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6729 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6729%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6731 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6731%num)
  (@Econst VarOrder.T (Fuint 1) [:: false]).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6775 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6775%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6796%num)) (@Eref VarOrder.T (5747%num)) (@Eref VarOrder.T (6727%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6776 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6776%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6796%num)) (@Eref VarOrder.T (5789%num)) (@Eref VarOrder.T (6729%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6777 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6777%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6796%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (6731%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6753 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6753%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6761%num)) (@Eref VarOrder.T (6775%num)) (@Eref VarOrder.T (6727%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6754 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6754%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6761%num)) (@Eref VarOrder.T (6776%num)) (@Eref VarOrder.T (6729%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6755 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6755%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6761%num)) (@Eref VarOrder.T (6777%num)) (@Eref VarOrder.T (6731%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6726 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6726%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6744%num)) (@Eref VarOrder.T (6727%num)) (@Eref VarOrder.T (6753%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6728 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6728%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6744%num)) (@Eref VarOrder.T (6729%num)) (@Eref VarOrder.T (6754%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6730 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6730%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6744%num)) (@Eref VarOrder.T (6731%num)) (@Eref VarOrder.T (6755%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6290 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6290%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6719%num)) (@Eref VarOrder.T (6727%num)) (@Eref VarOrder.T (6726%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6291 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6291%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6719%num)) (@Eref VarOrder.T (6729%num)) (@Eref VarOrder.T (6728%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6292 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6292%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6719%num)) (@Eref VarOrder.T (6731%num)) (@Eref VarOrder.T (6730%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5977 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5977%num)
  (@Eref VarOrder.T (6290%num)).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5980 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5980%num)
  (@Eref VarOrder.T (6291%num)).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5982 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5982%num)
  (@Eref VarOrder.T (6292%num)).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have Width : size (Store.acc (5789%num) (lane_store view)) = 32.
 { rewrite (lane_reference_connection view (5789%num) (6022%num) 32 ProtocolConnections.ProtocolConnections.member58693 T5789) fit_uint_low size_low. reflexivity. }
 have [T5984 [T5977 [T5980 [T5982 Captured]]]] := ProtocolIRead.ProtocolIRead.capture
 choices phase (view_types view) (lane_store view) T6000 T5747 T5789 T5784 T5749
 N6719 N6744 N6761 N5984 N6796 N6727 N6729 N6731 N6775 N6776 N6777 N6753 N6754 N6755 N6726 N6728 N6730 N6290 N6291 N6292 N5977 N5980 N5982 Width.
 have [word5929 [Value5929 Next5929]] := lane_driver_value view (5929%num) 1 (5767%num)
 r5929_decl_prefix r5929_decl_suffix r5929_drive_prefix r5929_drive_suffix
 r5929_driver_body r5929_decl_split r5929_drive_split r5929_is_reg
 r5929_decl_before r5929_decl_after r5929_drive_after.
 rewrite LoFormalExpr.LoFormalExpr.invalid_free_value in Value5929; last reflexivity.
 rewrite <- (Some_inj Value5929) in Next5929.
 unfold r5929_driver_body in Next5929. rewrite value_mux in Next5929.
 cbn [LoFirrtl.type_of_fexpr] in Next5929. rewrite T5984 !value_ref in Next5929.
 have [word5976 [Value5976 Next5976]] := lane_driver_value view (5976%num) 64 (5767%num)
 r5976_decl_prefix r5976_decl_suffix r5976_drive_prefix r5976_drive_suffix
 r5976_driver_body r5976_decl_split r5976_drive_split r5976_is_reg
 r5976_decl_before r5976_decl_after r5976_drive_after.
 rewrite LoFormalExpr.LoFormalExpr.invalid_free_value in Value5976; last reflexivity.
 rewrite <- (Some_inj Value5976) in Next5976.
 unfold r5976_driver_body in Next5976. rewrite value_mux in Next5976.
 cbn [LoFirrtl.type_of_fexpr] in Next5976. rewrite T5747 !value_ref in Next5976.
 have [word5978 [Value5978 Next5978]] := lane_driver_value view (5978%num) 64 (5767%num)
 r5978_decl_prefix r5978_decl_suffix r5978_drive_prefix r5978_drive_suffix
 r5978_driver_body r5978_decl_split r5978_drive_split r5978_is_reg
 r5978_decl_before r5978_decl_after r5978_drive_after.
 rewrite LoFormalExpr.LoFormalExpr.invalid_free_value in Value5978; last reflexivity.
 rewrite <- (Some_inj Value5978) in Next5978.
 unfold r5978_driver_body in Next5978. rewrite value_mux in Next5978.
 cbn [LoFirrtl.type_of_fexpr] in Next5978. rewrite T5977 !value_ref in Next5978.
 have [word5979 [Value5979 Next5979]] := lane_driver_value view (5979%num) 32 (5767%num)
 r5979_decl_prefix r5979_decl_suffix r5979_drive_prefix r5979_drive_suffix
 r5979_driver_body r5979_decl_split r5979_drive_split r5979_is_reg
 r5979_decl_before r5979_decl_after r5979_drive_after.
 rewrite LoFormalExpr.LoFormalExpr.invalid_free_value in Value5979; last reflexivity.
 rewrite <- (Some_inj Value5979) in Next5979.
 unfold r5979_driver_body in Next5979. rewrite value_mux in Next5979.
 cbn [LoFirrtl.type_of_fexpr] in Next5979. rewrite T5789 !value_ref in Next5979.
 have [word5981 [Value5981 Next5981]] := lane_driver_value view (5981%num) 64 (5767%num)
 r5981_decl_prefix r5981_decl_suffix r5981_drive_prefix r5981_drive_suffix
 r5981_driver_body r5981_decl_split r5981_drive_split r5981_is_reg
 r5981_decl_before r5981_decl_after r5981_drive_after.
 rewrite LoFormalExpr.LoFormalExpr.invalid_free_value in Value5981; last reflexivity.
 rewrite <- (Some_inj Value5981) in Next5981.
 unfold r5981_driver_body in Next5981. rewrite value_mux in Next5981.
 cbn [LoFirrtl.type_of_fexpr] in Next5981. rewrite T5980 !value_ref in Next5981.
 have [word5983 [Value5983 Next5983]] := lane_driver_value view (5983%num) 1 (5767%num)
 r5983_decl_prefix r5983_decl_suffix r5983_drive_prefix r5983_drive_suffix
 r5983_driver_body r5983_decl_split r5983_drive_split r5983_is_reg
 r5983_decl_before r5983_decl_after r5983_drive_after.
 rewrite LoFormalExpr.LoFormalExpr.invalid_free_value in Value5983; last reflexivity.
 rewrite <- (Some_inj Value5983) in Next5983.
 unfold r5983_driver_body in Next5983. rewrite value_mux in Next5983.
 cbn [LoFirrtl.type_of_fexpr] in Next5983. rewrite T5982 !value_ref in Next5983.
 unfold recorded.
 case Reset: (is_zero (Store.acc (5766%num) (lane_store view))); last first.
 { left. rewrite Reset in Next5929. exact Next5929. }
 case Fire: (is_zero (Store.acc (5984%num) (lane_store view))).
 { left. rewrite Reset !zext0 in Next5929.
    change (Store.acc (5929%num) (C.next_registers (view_state view)) = C.fit (Fuint 1) (Store.acc (5984%num) (lane_store view))) in Next5929.
    rewrite Next5929 fit_uint_low (is_zero_zeros Fire) low_zeros. reflexivity. }
 have [Data [Address Valid]] := Captured Fire (Protocol Reset Fire).
 right.
 rewrite Reset !zext0 in Next5976.
 change (Store.acc (5976%num) (C.next_registers (view_state view)) = C.fit (Fuint 64) (Store.acc (5747%num) (lane_store view))) in Next5976.
 rewrite Reset !zext0 in Next5978.
 change (Store.acc (5978%num) (C.next_registers (view_state view)) = C.fit (Fuint 64) (Store.acc (5977%num) (lane_store view))) in Next5978.
 rewrite Reset !zext0 in Next5979.
 change (Store.acc (5979%num) (C.next_registers (view_state view)) = C.fit (Fuint 32) (Store.acc (5789%num) (lane_store view))) in Next5979.
 rewrite Reset !zext0 in Next5981.
 change (Store.acc (5981%num) (C.next_registers (view_state view)) = C.fit (Fuint 64) (Store.acc (5980%num) (lane_store view))) in Next5981.
 rewrite Reset !zext0 in Next5983.
 change (Store.acc (5983%num) (C.next_registers (view_state view)) = C.fit (Fuint 1) (Store.acc (5982%num) (lane_store view))) in Next5983.
 rewrite Next5978 Next5976 Next5981 Next5979 Next5983 Data Address Valid fit_idempotent
 (ProtocolIRead.ProtocolIRead.fit_address _ Width) (fit_at_width _ _ Width).
 repeat split; exact Width.
Qed.
End ProtocolIEdge.
