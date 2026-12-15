From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane.
From NutTLBProtocol Require Import ProtocolBindings ProtocolTypes ProtocolConnections ProtocolDRead ProtocolDRegs.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane ProtocolDRegs.ProtocolDRegs.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Module ProtocolDEdge.
Definition response_ok s :=
 is_zero (Store.acc (3623%num) s) = true ->
 is_zero (Store.acc (4282%num) s) = false ->
 Store.acc (4298%num) s = [::false;true;false].
Definition recorded s :=
 Store.acc (4227%num) s = [::false] \/
 (Store.acc (4276%num) s = Store.acc (4274%num) s /\
 Store.acc (4279%num) s = zext 32 (Store.acc (4277%num) s) /\
 size (Store.acc (4277%num) s) = 32 /\
 Store.acc (4281%num) s = [::true]).
Theorem next_recorded {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) :
 response_ok (lane_store view) -> recorded (C.next_registers (view_state view)).
Proof.
 move=> Protocol.
 have T4298 : TE.vtyp (4298%num) (view_types view) = Fuint 3.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T3605 : TE.vtyp (3605%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T3649 : TE.vtyp (3649%num) (view_types view) = Fuint 32.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T3644 : TE.vtyp (3644%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T3607 : TE.vtyp (3607%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have N5017 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5017%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (4298%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. left. reflexivity. }
 have N5042 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5042%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (4298%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. left. reflexivity. }
 have N5059 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5059%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (4298%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. left. reflexivity. }
 have N4282 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4282%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3644%num)) (@Eref VarOrder.T (3607%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. left. reflexivity. }
 have N5093 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5093%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3644%num)) (@Eref VarOrder.T (3607%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. left. reflexivity. }
 have N5025 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5025%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. left. reflexivity. }
 have N5027 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5027%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. left. reflexivity. }
 have N5029 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5029%num)
  (@Econst VarOrder.T (Fuint 1) [:: false]).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. left. reflexivity. }
 have N5072 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5072%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (3605%num)) (@Eref VarOrder.T (5025%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5073 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5073%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (3649%num)) (@Eref VarOrder.T (5027%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5074 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5074%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (5029%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5051 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5051%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5072%num)) (@Eref VarOrder.T (5025%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5052 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5052%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5073%num)) (@Eref VarOrder.T (5027%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5053 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5053%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5074%num)) (@Eref VarOrder.T (5029%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5024 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5024%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5025%num)) (@Eref VarOrder.T (5051%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5026 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5026%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5027%num)) (@Eref VarOrder.T (5052%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5028 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5028%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5029%num)) (@Eref VarOrder.T (5053%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4589 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4589%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5025%num)) (@Eref VarOrder.T (5024%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4590 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4590%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5027%num)) (@Eref VarOrder.T (5026%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4591 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4591%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5029%num)) (@Eref VarOrder.T (5028%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4275 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4275%num)
  (@Eref VarOrder.T (4589%num)).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4278 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4278%num)
  (@Eref VarOrder.T (4590%num)).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4280 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4280%num)
  (@Eref VarOrder.T (4591%num)).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have Width : size (Store.acc (3649%num) (lane_store view)) = 32.
 { rewrite (lane_reference_connection view (3649%num) (4321%num) 32 ProtocolConnections.ProtocolConnections.member60731 T3649) fit_uint_low size_low. reflexivity. }
 have [T4282 [T4275 [T4278 [T4280 Captured]]]] := ProtocolDRead.ProtocolDRead.capture
 choices phase (view_types view) (lane_store view) T4298 T3605 T3649 T3644 T3607
 N5017 N5042 N5059 N4282 N5093 N5025 N5027 N5029 N5072 N5073 N5074 N5051 N5052 N5053 N5024 N5026 N5028 N4589 N4590 N4591 N4275 N4278 N4280 Width.
 have [word4227 [Value4227 Next4227]] := lane_driver_value view (4227%num) 1 (3624%num)
 r4227_decl_prefix r4227_decl_suffix r4227_drive_prefix r4227_drive_suffix
 r4227_driver_body r4227_decl_split r4227_drive_split r4227_is_reg
 r4227_decl_before r4227_decl_after r4227_drive_after.
 rewrite LoFormalExpr.LoFormalExpr.invalid_free_value in Value4227; last reflexivity.
 rewrite <- (Some_inj Value4227) in Next4227.
 unfold r4227_driver_body in Next4227. rewrite value_mux in Next4227.
 cbn [LoFirrtl.type_of_fexpr] in Next4227. rewrite T4282 !value_ref in Next4227.
 have [word4274 [Value4274 Next4274]] := lane_driver_value view (4274%num) 64 (3624%num)
 r4274_decl_prefix r4274_decl_suffix r4274_drive_prefix r4274_drive_suffix
 r4274_driver_body r4274_decl_split r4274_drive_split r4274_is_reg
 r4274_decl_before r4274_decl_after r4274_drive_after.
 rewrite LoFormalExpr.LoFormalExpr.invalid_free_value in Value4274; last reflexivity.
 rewrite <- (Some_inj Value4274) in Next4274.
 unfold r4274_driver_body in Next4274. rewrite value_mux in Next4274.
 cbn [LoFirrtl.type_of_fexpr] in Next4274. rewrite T3605 !value_ref in Next4274.
 have [word4276 [Value4276 Next4276]] := lane_driver_value view (4276%num) 64 (3624%num)
 r4276_decl_prefix r4276_decl_suffix r4276_drive_prefix r4276_drive_suffix
 r4276_driver_body r4276_decl_split r4276_drive_split r4276_is_reg
 r4276_decl_before r4276_decl_after r4276_drive_after.
 rewrite LoFormalExpr.LoFormalExpr.invalid_free_value in Value4276; last reflexivity.
 rewrite <- (Some_inj Value4276) in Next4276.
 unfold r4276_driver_body in Next4276. rewrite value_mux in Next4276.
 cbn [LoFirrtl.type_of_fexpr] in Next4276. rewrite T4275 !value_ref in Next4276.
 have [word4277 [Value4277 Next4277]] := lane_driver_value view (4277%num) 32 (3624%num)
 r4277_decl_prefix r4277_decl_suffix r4277_drive_prefix r4277_drive_suffix
 r4277_driver_body r4277_decl_split r4277_drive_split r4277_is_reg
 r4277_decl_before r4277_decl_after r4277_drive_after.
 rewrite LoFormalExpr.LoFormalExpr.invalid_free_value in Value4277; last reflexivity.
 rewrite <- (Some_inj Value4277) in Next4277.
 unfold r4277_driver_body in Next4277. rewrite value_mux in Next4277.
 cbn [LoFirrtl.type_of_fexpr] in Next4277. rewrite T3649 !value_ref in Next4277.
 have [word4279 [Value4279 Next4279]] := lane_driver_value view (4279%num) 64 (3624%num)
 r4279_decl_prefix r4279_decl_suffix r4279_drive_prefix r4279_drive_suffix
 r4279_driver_body r4279_decl_split r4279_drive_split r4279_is_reg
 r4279_decl_before r4279_decl_after r4279_drive_after.
 rewrite LoFormalExpr.LoFormalExpr.invalid_free_value in Value4279; last reflexivity.
 rewrite <- (Some_inj Value4279) in Next4279.
 unfold r4279_driver_body in Next4279. rewrite value_mux in Next4279.
 cbn [LoFirrtl.type_of_fexpr] in Next4279. rewrite T4278 !value_ref in Next4279.
 have [word4281 [Value4281 Next4281]] := lane_driver_value view (4281%num) 1 (3624%num)
 r4281_decl_prefix r4281_decl_suffix r4281_drive_prefix r4281_drive_suffix
 r4281_driver_body r4281_decl_split r4281_drive_split r4281_is_reg
 r4281_decl_before r4281_decl_after r4281_drive_after.
 rewrite LoFormalExpr.LoFormalExpr.invalid_free_value in Value4281; last reflexivity.
 rewrite <- (Some_inj Value4281) in Next4281.
 unfold r4281_driver_body in Next4281. rewrite value_mux in Next4281.
 cbn [LoFirrtl.type_of_fexpr] in Next4281. rewrite T4280 !value_ref in Next4281.
 unfold recorded.
 case Reset: (is_zero (Store.acc (3623%num) (lane_store view))); last first.
 { left. rewrite Reset in Next4227. exact Next4227. }
 case Fire: (is_zero (Store.acc (4282%num) (lane_store view))).
 { left. rewrite Reset !zext0 in Next4227.
    change (Store.acc (4227%num) (C.next_registers (view_state view)) = C.fit (Fuint 1) (Store.acc (4282%num) (lane_store view))) in Next4227.
    rewrite Next4227 fit_uint_low (is_zero_zeros Fire) low_zeros. reflexivity. }
 have [Data [Address Valid]] := Captured Fire (Protocol Reset Fire).
 right.
 rewrite Reset !zext0 in Next4274.
 change (Store.acc (4274%num) (C.next_registers (view_state view)) = C.fit (Fuint 64) (Store.acc (3605%num) (lane_store view))) in Next4274.
 rewrite Reset !zext0 in Next4276.
 change (Store.acc (4276%num) (C.next_registers (view_state view)) = C.fit (Fuint 64) (Store.acc (4275%num) (lane_store view))) in Next4276.
 rewrite Reset !zext0 in Next4277.
 change (Store.acc (4277%num) (C.next_registers (view_state view)) = C.fit (Fuint 32) (Store.acc (3649%num) (lane_store view))) in Next4277.
 rewrite Reset !zext0 in Next4279.
 change (Store.acc (4279%num) (C.next_registers (view_state view)) = C.fit (Fuint 64) (Store.acc (4278%num) (lane_store view))) in Next4279.
 rewrite Reset !zext0 in Next4281.
 change (Store.acc (4281%num) (C.next_registers (view_state view)) = C.fit (Fuint 1) (Store.acc (4280%num) (lane_store view))) in Next4281.
 rewrite Next4276 Next4274 Next4279 Next4277 Next4281 Data Address Valid fit_idempotent
 (ProtocolDRead.ProtocolDRead.fit_address _ Width) (fit_at_width _ _ Width).
 repeat split; exact Width.
Qed.
End ProtocolDEdge.
