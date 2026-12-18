From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution TLBRegisters TLBBindings TLBCanonical TLBReadMuxGeneral.
From NutTLBProtocol Require Import ProtocolDRead.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualFlatEdgeView ActualRegisterLane ProtocolDRegs.
Strategy -100 [nut_pending nut_initial_known].
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.

Module IndividualDEdge.
Inductive item := Data | Address | Valid.
Definition response_ok field s :=
 is_zero (Store.acc (3623%num) s) = true ->
 is_zero (Store.acc (4282%num) s) = false ->
 match field with
 | Data => TLBReadMuxGeneral.TLBReadMuxGeneral.selected s=true \/
    C.fit (Fuint 64) (Store.acc (3605%num) s)=zeros 64
 | Address => TLBReadMuxGeneral.TLBReadMuxGeneral.selected s=true \/
    zext 32 (Store.acc (3649%num) s)=zeros 64
 | Valid => TLBReadMuxGeneral.TLBReadMuxGeneral.selected s=true
 end.
Definition recorded field s := Store.acc (4227%num) s=[::false] \/
 match field with
 | Data => Store.acc (4276%num) s=Store.acc (4274%num) s
 | Address => Store.acc (4279%num) s=zext 32 (Store.acc (4277%num) s) /\
              size (Store.acc (4277%num) s)=32
 | Valid => Store.acc (4281%num) s=[::true]
 end.
Theorem next_recorded field {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) :
 response_ok field (lane_store view) -> recorded field (C.next_registers (view_state view)).
Proof.
 move=> Protocol.
 have T4298 : TE.vtyp (4298%num) (view_types view) = Fuint 3.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T3605 : TE.vtyp (3605%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T3649 : TE.vtyp (3649%num) (view_types view) = Fuint 32.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T3644 : TE.vtyp (3644%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T3607 : TE.vtyp (3607%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have N5017 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5017%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (4298%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. left. reflexivity. }
 have N5042 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5042%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (4298%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. left. reflexivity. }
 have N5059 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5059%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (4298%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. left. reflexivity. }
 have N4282 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4282%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3644%num)) (@Eref VarOrder.T (3607%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. left. reflexivity. }
 have N5093 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5093%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3644%num)) (@Eref VarOrder.T (3607%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. left. reflexivity. }
 have N5025 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5025%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. left. reflexivity. }
 have N5027 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5027%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. left. reflexivity. }
 have N5029 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5029%num)
  (@Econst VarOrder.T (Fuint 1) [:: false]).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. left. reflexivity. }
 have N5072 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5072%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (3605%num)) (@Eref VarOrder.T (5025%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5073 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5073%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (3649%num)) (@Eref VarOrder.T (5027%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5074 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5074%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (5029%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5051 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5051%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5072%num)) (@Eref VarOrder.T (5025%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5052 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5052%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5073%num)) (@Eref VarOrder.T (5027%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5053 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5053%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5074%num)) (@Eref VarOrder.T (5029%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5024 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5024%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5025%num)) (@Eref VarOrder.T (5051%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5026 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5026%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5027%num)) (@Eref VarOrder.T (5052%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5028 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5028%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5029%num)) (@Eref VarOrder.T (5053%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4589 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4589%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5025%num)) (@Eref VarOrder.T (5024%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4590 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4590%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5027%num)) (@Eref VarOrder.T (5026%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4591 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4591%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5029%num)) (@Eref VarOrder.T (5028%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4275 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4275%num)
  (@Eref VarOrder.T (4589%num)).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4278 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4278%num)
  (@Eref VarOrder.T (4590%num)).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4280 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4280%num)
  (@Eref VarOrder.T (4591%num)).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have Width : size (Store.acc (3649%num) (lane_store view)) = 32.
 { rewrite (lane_reference_connection view (3649%num) (4321%num) 32 ProtocolConnections.member98488 T3649) fit_uint_low size_low. reflexivity. }
 have [T4282 [T4275 [T4278 [T4280 Captured]]]] := TLBReadMuxGeneral.TLBReadMuxGeneral.capture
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
 have [DataValue [AddressValue ValidValue]] := Captured.
 have Permit:=Protocol Reset Fire.
 right.
 rewrite Reset !zext0 in Next4274 Next4276 Next4277 Next4279 Next4281.
 change (Store.acc (4274%num) (C.next_registers (view_state view)) = C.fit (Fuint 64) (Store.acc (3605%num) (lane_store view))) in Next4274.
 change (Store.acc (4276%num) (C.next_registers (view_state view)) = C.fit (Fuint 64) (Store.acc (4275%num) (lane_store view))) in Next4276.
 change (Store.acc (4277%num) (C.next_registers (view_state view)) = C.fit (Fuint 32) (Store.acc (3649%num) (lane_store view))) in Next4277.
 change (Store.acc (4279%num) (C.next_registers (view_state view)) = C.fit (Fuint 64) (Store.acc (4278%num) (lane_store view))) in Next4279.
 change (Store.acc (4281%num) (C.next_registers (view_state view)) = C.fit (Fuint 1) (Store.acc (4280%num) (lane_store view))) in Next4281.
 destruct field.
 - rewrite Next4276 Next4274 DataValue.
   destruct Permit as [Selected|Zero].
   + by rewrite Selected fit_idempotent.
   + case Selected:(TLBReadMuxGeneral.TLBReadMuxGeneral.selected (lane_store view));
       first by rewrite fit_idempotent.
     by rewrite Zero.
 - rewrite Next4279 Next4277 AddressValue (fit_at_width _ _ Width).
   split;last exact Width.
   destruct Permit as [Selected|Zero].
   + by rewrite Selected (TLBReadMuxGeneral.TLBReadMuxGeneral.fit_address _ Width).
   + case Selected:(TLBReadMuxGeneral.TLBReadMuxGeneral.selected (lane_store view));
       first exact (TLBReadMuxGeneral.TLBReadMuxGeneral.fit_address _ Width).
     by rewrite Zero.
 - by rewrite Next4281 ValidValue Permit.

Qed.
End IndividualDEdge.

Import IndividualDEdge.
Module IndividualDObservation.
Definition safe field s := Store.acc (4227%num) s=[::false] \/
 Store.acc (match field with Data=>4225%num | Address=>4228%num | Valid=>4230%num end) s=[::true].
Lemma address_compare x : size x = 32 ->
 LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 64) (Fuint 32) (zext 32 x) x = [::true].
Proof.
 intro W. cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite size_zext W. change ([:: (zext 0 (zext 32 x) == zext 32 x)] = [::true]).
 by rewrite zext0 eqxx.
Qed.
Theorem current_safe field {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) old :
 C.state_at [::] previous = Some old ->
 recorded field (C.next_registers old) -> safe field (lane_store view).
Proof.
 move=> Root Previous.
 have H4227 := lane_current_carry view (4227%num) 1 (3624%num)
 r4227_decl_prefix r4227_decl_suffix old Root r4227_decl_split r4227_decl_after r4227_pending_frame.
 have H4274 := lane_current_carry view (4274%num) 64 (3624%num)
 r4274_decl_prefix r4274_decl_suffix old Root r4274_decl_split r4274_decl_after r4274_pending_frame.
 have H4276 := lane_current_carry view (4276%num) 64 (3624%num)
 r4276_decl_prefix r4276_decl_suffix old Root r4276_decl_split r4276_decl_after r4276_pending_frame.
 have H4277 := lane_current_carry view (4277%num) 32 (3624%num)
 r4277_decl_prefix r4277_decl_suffix old Root r4277_decl_split r4277_decl_after r4277_pending_frame.
 have H4279 := lane_current_carry view (4279%num) 64 (3624%num)
 r4279_decl_prefix r4279_decl_suffix old Root r4279_decl_split r4279_decl_after r4279_pending_frame.
 have H4281 := lane_current_carry view (4281%num) 1 (3624%num)
 r4281_decl_prefix r4281_decl_suffix old Root r4281_decl_split r4281_decl_after r4281_pending_frame.
 unfold recorded in Previous. rewrite -H4227 -H4274 -H4276 -H4277 -H4279 -H4281 in Previous.
 destruct Previous as [No|Value];first by left.
 right.
 have T4274 : TE.vtyp (4274%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T4276 : TE.vtyp (4276%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T4277 : TE.vtyp (4277%num) (view_types view) = Fuint 32.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T4279 : TE.vtyp (4279%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T4281 : TE.vtyp (4281%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 destruct field.
 - have N4225 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4225%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4276%num)) (@Eref VarOrder.T (4274%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V4225] := node_legacy choices phase [::] (view_types view) (lane_store view) _ _ N4225 Logic.eq_refl.
 rewrite value_binary in V4225. cbn [LoFirrtl.type_of_fexpr] in V4225.
 rewrite T4276 T4274 !value_ref Value unsigned_equality_reflexive in V4225.
 exact V4225.
 - case:Value=>Address Width.
   have N4228 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4228%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4279%num)) (@Eref VarOrder.T (4277%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V4228] := node_legacy choices phase [::] (view_types view) (lane_store view) _ _ N4228 Logic.eq_refl.
 rewrite value_binary in V4228. cbn [LoFirrtl.type_of_fexpr] in V4228.
 rewrite T4279 T4277 !value_ref Address (address_compare _ Width) in V4228.
 exact V4228.
 - have N4230 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4230%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4281%num)) (@Econst VarOrder.T (Fuint 1) [:: true])).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V4230] := node_legacy choices phase [::] (view_types view) (lane_store view) _ _ N4230 Logic.eq_refl.
 rewrite value_binary in V4230. cbn [LoFirrtl.type_of_fexpr] in V4230.
 rewrite T4281 !value_ref Value in V4230.
 exact V4230.

Qed.
End IndividualDObservation.

Import IndividualDObservation X0TypeEnvironment.
Module IndividualDAssertions.
Lemma fire_bit : TE.vtyp (4227%num) canonical_types = Fuint 1.
Proof.
 have Member : List.In ((4227%num),1) ProtocolTypes.fields.
 { unfold ProtocolTypes.fields. repeat (first [left;reflexivity|right]). }
 have Ty := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ProtocolTypes.field_types Member.
 have Frame := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ProtocolTypes.field_frames Member.
 unfold canonical_types. rewrite (complete_types_frame _ _ Frame). exact (elimT eqP Ty).
Qed.
Local Opaque LoVerification.LoVerification.complete_types TE.vtyp.
Theorem check0 choices phase states state :
 C.state_at [::] states = Some state -> safe Data (C.current_values state) ->
 lo_assert_dtlb_tlbExec_assert_2_0 choices phase states.
Proof.
 move=> Root Safe.
 unfold lo_assert_dtlb_tlbExec_assert_2_0.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 0 choices phase lo_assert_0_enable lo_assert_0_predicate states
 nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> [_ Enabled].
 destruct Safe as [Off|Chosen].
 - rewrite (F.invalid_free_value lo_assert_0_enable choices phase [::] (F.PropertyEnable 0)
     (C.current_values state) canonical_types (erefl true)) in Enabled.
   have E := Some_inj Enabled.
   unfold lo_assert_0_enable in E. rewrite !value_binary in E.
   cbn [LoFirrtl.type_of_fexpr] in E.
   rewrite fire_bit ProtocolGuards.assert0_canonical_guard_type
     !value_literal !value_ref Off in E.
   destruct (Store.acc (4226%num) (C.current_values state)) as [|b tail]; discriminate E.
 - split; first exact ProtocolCanonical.assert0_canonical_predicate_type.
   change (Some (Store.acc (4225%num) (C.current_values state)) = Some [::true]).
   exact (f_equal (@Some bits) Chosen).
Qed.
Theorem check1 choices phase states state :
 C.state_at [::] states = Some state -> safe Address (C.current_values state) ->
 lo_assert_dtlb_tlbExec_assert_1_1 choices phase states.
Proof.
 move=> Root Safe.
 unfold lo_assert_dtlb_tlbExec_assert_1_1.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 1 choices phase lo_assert_1_enable lo_assert_1_predicate states
 nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> [_ Enabled].
 destruct Safe as [Off|Chosen].
 - rewrite (F.invalid_free_value lo_assert_1_enable choices phase [::] (F.PropertyEnable 1)
     (C.current_values state) canonical_types (erefl true)) in Enabled.
   have E := Some_inj Enabled.
   unfold lo_assert_1_enable in E. rewrite !value_binary in E.
   cbn [LoFirrtl.type_of_fexpr] in E.
   rewrite fire_bit ProtocolGuards.assert1_canonical_guard_type
     !value_literal !value_ref Off in E.
   destruct (Store.acc (4229%num) (C.current_values state)) as [|b tail]; discriminate E.
 - split; first exact ProtocolCanonical.assert1_canonical_predicate_type.
   change (Some (Store.acc (4228%num) (C.current_values state)) = Some [::true]).
   exact (f_equal (@Some bits) Chosen).
Qed.
Theorem check2 choices phase states state :
 C.state_at [::] states = Some state -> safe Valid (C.current_values state) ->
 lo_assert_dtlb_tlbExec_assert_2 choices phase states.
Proof.
 move=> Root Safe.
 unfold lo_assert_dtlb_tlbExec_assert_2.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 2 choices phase lo_assert_2_enable lo_assert_2_predicate states
 nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> [_ Enabled].
 destruct Safe as [Off|Chosen].
 - rewrite (F.invalid_free_value lo_assert_2_enable choices phase [::] (F.PropertyEnable 2)
     (C.current_values state) canonical_types (erefl true)) in Enabled.
   have E := Some_inj Enabled.
   unfold lo_assert_2_enable in E. rewrite !value_binary in E.
   cbn [LoFirrtl.type_of_fexpr] in E.
   rewrite fire_bit ProtocolGuards.assert2_canonical_guard_type
     !value_literal !value_ref Off in E.
   destruct (Store.acc (4231%num) (C.current_values state)) as [|b tail]; discriminate E.
 - split; first exact ProtocolCanonical.assert2_canonical_predicate_type.
   change (Some (Store.acc (4230%num) (C.current_values state)) = Some [::true]).
   exact (f_equal (@Some bits) Chosen).
Qed.
End IndividualDAssertions.

Import ProtocolRun IndividualDAssertions.
Module IndividualDTLBReadProtocol.
Definition supported_run field := supported (response_ok field).
Theorem run_safe choices inputs result field :
 generated_lo_run choices inputs = Some result -> supported_run field choices inputs ->
 exists state, C.state_at [::] (C.final_state result) = Some state /\ safe field (C.current_values state).
Proof.
 apply (final_safe choices inputs result (response_ok field) (recorded field) (safe field)).
 - move=> initial Initialize.
   have [state [Root [Current Next]]] := RFInitializationBase.initial_evaluation_register_zero
    choices F.Initial 1 [::lo_module_0] 0%num [::] [::]
    (head (C.zero_sample lo_module_0_ports) (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))
    initial lo_module_0_ports lo_module_0_stmts (4227%num) 1 (3624%num)
    r4227_decl_prefix r4227_decl_suffix nutcore_top_lookup r4227_decl_split r4227_decl_after r4227_pending_frame Initialize.
   exists state. split; first exact Root.
   split; left; [exact Current|exact Next].
 - move=> phase previous sample states view. exact (next_recorded field view).
 - move=> phase previous sample states view old. exact (current_safe field view old).
Qed.
Theorem generated_assert0 choices inputs result :
 generated_lo_run choices inputs = Some result -> supported_run Data choices inputs ->
 lo_assert_dtlb_tlbExec_assert_2_0 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Protocol. have [state [Root Safe]] := run_safe _ _ _ Data Run Protocol.
 exact (check0 choices (R.observation_phase inputs) (C.final_state result) state Root Safe).
Qed.

Theorem generated_assert1 choices inputs result :
 generated_lo_run choices inputs = Some result -> supported_run Address choices inputs ->
 lo_assert_dtlb_tlbExec_assert_1_1 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Protocol. have [state [Root Safe]] := run_safe _ _ _ Address Run Protocol.
 exact (check1 choices (R.observation_phase inputs) (C.final_state result) state Root Safe).
Qed.

Theorem generated_assert2 choices inputs result :
 generated_lo_run choices inputs = Some result -> supported_run Valid choices inputs ->
 lo_assert_dtlb_tlbExec_assert_2 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Protocol. have [state [Root Safe]] := run_safe _ _ _ Valid Run Protocol.
 exact (check2 choices (R.observation_phase inputs) (C.final_state result) state Root Safe).
Qed.

End IndividualDTLBReadProtocol.

Print Assumptions IndividualDTLBReadProtocol.generated_assert0.
Print Assumptions IndividualDTLBReadProtocol.generated_assert1.
Print Assumptions IndividualDTLBReadProtocol.generated_assert2.
