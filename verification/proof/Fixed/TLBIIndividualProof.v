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
From NutFixed Require Import TLBExecution TLBRegisters TLBBindings TLBCanonical TLBReadMuxIGeneral.
From NutTLBProtocol Require Import ProtocolIRead.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualFlatEdgeView ActualRegisterLane ProtocolIRegs.
Strategy -100 [nut_pending nut_initial_known].
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.

Module IndividualIEdge.
Inductive item := Data | Address | Valid.
Definition response_ok field s :=
 is_zero (Store.acc (5766%num) s) = true ->
 is_zero (Store.acc (5984%num) s) = false ->
 match field with
 | Data => TLBReadMuxIGeneral.TLBReadMuxIGeneral.selected s=true \/
    C.fit (Fuint 64) (Store.acc (5747%num) s)=zeros 64
 | Address => TLBReadMuxIGeneral.TLBReadMuxIGeneral.selected s=true \/
    zext 32 (Store.acc (5789%num) s)=zeros 64
 | Valid => TLBReadMuxIGeneral.TLBReadMuxIGeneral.selected s=true
 end.
Definition recorded field s := Store.acc (5929%num) s=[::false] \/
 match field with
 | Data => Store.acc (5978%num) s=Store.acc (5976%num) s
 | Address => Store.acc (5981%num) s=zext 32 (Store.acc (5979%num) s) /\
              size (Store.acc (5979%num) s)=32
 | Valid => Store.acc (5983%num) s=[::true]
 end.
Theorem next_recorded field {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) :
 response_ok field (lane_store view) -> recorded field (C.next_registers (view_state view)).
Proof.
 move=> Protocol.
 have T6000 : TE.vtyp (6000%num) (view_types view) = Fuint 3.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5747 : TE.vtyp (5747%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5789 : TE.vtyp (5789%num) (view_types view) = Fuint 32.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5784 : TE.vtyp (5784%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5749 : TE.vtyp (5749%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have N6719 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6719%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (6000%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6744 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6744%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (6000%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6761 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6761%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (6000%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5984 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5984%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5784%num)) (@Eref VarOrder.T (5749%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6796 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6796%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5784%num)) (@Eref VarOrder.T (5749%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6727 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6727%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6729 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6729%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6731 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6731%num)
  (@Econst VarOrder.T (Fuint 1) [:: false]).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6775 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6775%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6796%num)) (@Eref VarOrder.T (5747%num)) (@Eref VarOrder.T (6727%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6776 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6776%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6796%num)) (@Eref VarOrder.T (5789%num)) (@Eref VarOrder.T (6729%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6777 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6777%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6796%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (6731%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6753 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6753%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6761%num)) (@Eref VarOrder.T (6775%num)) (@Eref VarOrder.T (6727%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6754 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6754%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6761%num)) (@Eref VarOrder.T (6776%num)) (@Eref VarOrder.T (6729%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6755 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6755%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6761%num)) (@Eref VarOrder.T (6777%num)) (@Eref VarOrder.T (6731%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6726 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6726%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6744%num)) (@Eref VarOrder.T (6727%num)) (@Eref VarOrder.T (6753%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6728 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6728%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6744%num)) (@Eref VarOrder.T (6729%num)) (@Eref VarOrder.T (6754%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6730 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6730%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6744%num)) (@Eref VarOrder.T (6731%num)) (@Eref VarOrder.T (6755%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6290 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6290%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6719%num)) (@Eref VarOrder.T (6727%num)) (@Eref VarOrder.T (6726%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6291 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6291%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6719%num)) (@Eref VarOrder.T (6729%num)) (@Eref VarOrder.T (6728%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N6292 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (6292%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (6719%num)) (@Eref VarOrder.T (6731%num)) (@Eref VarOrder.T (6730%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5977 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5977%num)
  (@Eref VarOrder.T (6290%num)).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5980 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5980%num)
  (@Eref VarOrder.T (6291%num)).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5982 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5982%num)
  (@Eref VarOrder.T (6292%num)).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have Width : size (Store.acc (5789%num) (lane_store view)) = 32.
 { rewrite (lane_reference_connection view (5789%num) (6022%num) 32 ProtocolConnections.member96450 T5789) fit_uint_low size_low. reflexivity. }
 have [T5984 [T5977 [T5980 [T5982 Captured]]]] := TLBReadMuxIGeneral.TLBReadMuxIGeneral.capture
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
 have [DataValue [AddressValue ValidValue]] := Captured.
 have Permit:=Protocol Reset Fire.
 right.
 rewrite Reset !zext0 in Next5976 Next5978 Next5979 Next5981 Next5983.
 change (Store.acc (5976%num) (C.next_registers (view_state view)) = C.fit (Fuint 64) (Store.acc (5747%num) (lane_store view))) in Next5976.
 change (Store.acc (5978%num) (C.next_registers (view_state view)) = C.fit (Fuint 64) (Store.acc (5977%num) (lane_store view))) in Next5978.
 change (Store.acc (5979%num) (C.next_registers (view_state view)) = C.fit (Fuint 32) (Store.acc (5789%num) (lane_store view))) in Next5979.
 change (Store.acc (5981%num) (C.next_registers (view_state view)) = C.fit (Fuint 64) (Store.acc (5980%num) (lane_store view))) in Next5981.
 change (Store.acc (5983%num) (C.next_registers (view_state view)) = C.fit (Fuint 1) (Store.acc (5982%num) (lane_store view))) in Next5983.
 destruct field.
 - rewrite Next5978 Next5976 DataValue.
   destruct Permit as [Selected|Zero].
   + by rewrite Selected fit_idempotent.
   + case Selected:(TLBReadMuxIGeneral.TLBReadMuxIGeneral.selected (lane_store view));
       first by rewrite fit_idempotent.
     by rewrite Zero.
 - rewrite Next5981 Next5979 AddressValue (fit_at_width _ _ Width).
   split;last exact Width.
   destruct Permit as [Selected|Zero].
   + by rewrite Selected (TLBReadMuxIGeneral.TLBReadMuxIGeneral.fit_address _ Width).
   + case Selected:(TLBReadMuxIGeneral.TLBReadMuxIGeneral.selected (lane_store view));
       first exact (TLBReadMuxIGeneral.TLBReadMuxIGeneral.fit_address _ Width).
     by rewrite Zero.
 - by rewrite Next5983 ValidValue Permit.

Qed.
End IndividualIEdge.

Import IndividualIEdge.
Module IndividualIObservation.
Definition safe field s := Store.acc (5929%num) s=[::false] \/
 Store.acc (match field with Data=>5927%num | Address=>5930%num | Valid=>5932%num end) s=[::true].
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
 have H5929 := lane_current_carry view (5929%num) 1 (5767%num)
 r5929_decl_prefix r5929_decl_suffix old Root r5929_decl_split r5929_decl_after r5929_pending_frame.
 have H5976 := lane_current_carry view (5976%num) 64 (5767%num)
 r5976_decl_prefix r5976_decl_suffix old Root r5976_decl_split r5976_decl_after r5976_pending_frame.
 have H5978 := lane_current_carry view (5978%num) 64 (5767%num)
 r5978_decl_prefix r5978_decl_suffix old Root r5978_decl_split r5978_decl_after r5978_pending_frame.
 have H5979 := lane_current_carry view (5979%num) 32 (5767%num)
 r5979_decl_prefix r5979_decl_suffix old Root r5979_decl_split r5979_decl_after r5979_pending_frame.
 have H5981 := lane_current_carry view (5981%num) 64 (5767%num)
 r5981_decl_prefix r5981_decl_suffix old Root r5981_decl_split r5981_decl_after r5981_pending_frame.
 have H5983 := lane_current_carry view (5983%num) 1 (5767%num)
 r5983_decl_prefix r5983_decl_suffix old Root r5983_decl_split r5983_decl_after r5983_pending_frame.
 unfold recorded in Previous. rewrite -H5929 -H5976 -H5978 -H5979 -H5981 -H5983 in Previous.
 destruct Previous as [No|Value];first by left.
 right.
 have T5976 : TE.vtyp (5976%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5978 : TE.vtyp (5978%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5979 : TE.vtyp (5979%num) (view_types view) = Fuint 32.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5981 : TE.vtyp (5981%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5983 : TE.vtyp (5983%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 destruct field.
 - have N5927 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5927%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5978%num)) (@Eref VarOrder.T (5976%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V5927] := node_legacy choices phase [::] (view_types view) (lane_store view) _ _ N5927 Logic.eq_refl.
 rewrite value_binary in V5927. cbn [LoFirrtl.type_of_fexpr] in V5927.
 rewrite T5978 T5976 !value_ref Value unsigned_equality_reflexive in V5927.
 exact V5927.
 - case:Value=>Address Width.
   have N5930 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5930%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5981%num)) (@Eref VarOrder.T (5979%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V5930] := node_legacy choices phase [::] (view_types view) (lane_store view) _ _ N5930 Logic.eq_refl.
 rewrite value_binary in V5930. cbn [LoFirrtl.type_of_fexpr] in V5930.
 rewrite T5981 T5979 !value_ref Address (address_compare _ Width) in V5930.
 exact V5930.
 - have N5932 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5932%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5983%num)) (@Econst VarOrder.T (Fuint 1) [:: true])).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V5932] := node_legacy choices phase [::] (view_types view) (lane_store view) _ _ N5932 Logic.eq_refl.
 rewrite value_binary in V5932. cbn [LoFirrtl.type_of_fexpr] in V5932.
 rewrite T5983 !value_ref Value in V5932.
 exact V5932.

Qed.
End IndividualIObservation.

Import IndividualIObservation X0TypeEnvironment.
Module IndividualIAssertions.
Lemma fire_bit : TE.vtyp (5929%num) canonical_types = Fuint 1.
Proof.
 have Member : List.In ((5929%num),1) ProtocolTypes.fields.
 { unfold ProtocolTypes.fields. repeat (first [left;reflexivity|right]). }
 have Ty := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ProtocolTypes.field_types Member.
 have Frame := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ProtocolTypes.field_frames Member.
 unfold canonical_types. rewrite (complete_types_frame _ _ Frame). exact (elimT eqP Ty).
Qed.
Local Opaque LoVerification.LoVerification.complete_types TE.vtyp.
Theorem check3 choices phase states state :
 C.state_at [::] states = Some state -> safe Data (C.current_values state) ->
 lo_assert_itlb_tlbExec_assert_2_3 choices phase states.
Proof.
 move=> Root Safe.
 unfold lo_assert_itlb_tlbExec_assert_2_3.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 3 choices phase lo_assert_3_enable lo_assert_3_predicate states
 nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> [_ Enabled].
 destruct Safe as [Off|Chosen].
 - rewrite (F.invalid_free_value lo_assert_3_enable choices phase [::] (F.PropertyEnable 3)
     (C.current_values state) canonical_types (erefl true)) in Enabled.
   have E := Some_inj Enabled.
   unfold lo_assert_3_enable in E. rewrite !value_binary in E.
   cbn [LoFirrtl.type_of_fexpr] in E.
   rewrite fire_bit ProtocolGuards.assert3_canonical_guard_type
     !value_literal !value_ref Off in E.
   destruct (Store.acc (5928%num) (C.current_values state)) as [|b tail]; discriminate E.
 - split; first exact ProtocolCanonical.assert3_canonical_predicate_type.
   change (Some (Store.acc (5927%num) (C.current_values state)) = Some [::true]).
   exact (f_equal (@Some bits) Chosen).
Qed.
Theorem check4 choices phase states state :
 C.state_at [::] states = Some state -> safe Address (C.current_values state) ->
 lo_assert_itlb_tlbExec_assert_1_4 choices phase states.
Proof.
 move=> Root Safe.
 unfold lo_assert_itlb_tlbExec_assert_1_4.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 4 choices phase lo_assert_4_enable lo_assert_4_predicate states
 nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> [_ Enabled].
 destruct Safe as [Off|Chosen].
 - rewrite (F.invalid_free_value lo_assert_4_enable choices phase [::] (F.PropertyEnable 4)
     (C.current_values state) canonical_types (erefl true)) in Enabled.
   have E := Some_inj Enabled.
   unfold lo_assert_4_enable in E. rewrite !value_binary in E.
   cbn [LoFirrtl.type_of_fexpr] in E.
   rewrite fire_bit ProtocolGuards.assert4_canonical_guard_type
     !value_literal !value_ref Off in E.
   destruct (Store.acc (5931%num) (C.current_values state)) as [|b tail]; discriminate E.
 - split; first exact ProtocolCanonical.assert4_canonical_predicate_type.
   change (Some (Store.acc (5930%num) (C.current_values state)) = Some [::true]).
   exact (f_equal (@Some bits) Chosen).
Qed.
Theorem check5 choices phase states state :
 C.state_at [::] states = Some state -> safe Valid (C.current_values state) ->
 lo_assert_itlb_tlbExec_assert_5 choices phase states.
Proof.
 move=> Root Safe.
 unfold lo_assert_itlb_tlbExec_assert_5.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 5 choices phase lo_assert_5_enable lo_assert_5_predicate states
 nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> [_ Enabled].
 destruct Safe as [Off|Chosen].
 - rewrite (F.invalid_free_value lo_assert_5_enable choices phase [::] (F.PropertyEnable 5)
     (C.current_values state) canonical_types (erefl true)) in Enabled.
   have E := Some_inj Enabled.
   unfold lo_assert_5_enable in E. rewrite !value_binary in E.
   cbn [LoFirrtl.type_of_fexpr] in E.
   rewrite fire_bit ProtocolGuards.assert5_canonical_guard_type
     !value_literal !value_ref Off in E.
   destruct (Store.acc (5933%num) (C.current_values state)) as [|b tail]; discriminate E.
 - split; first exact ProtocolCanonical.assert5_canonical_predicate_type.
   change (Some (Store.acc (5932%num) (C.current_values state)) = Some [::true]).
   exact (f_equal (@Some bits) Chosen).
Qed.
End IndividualIAssertions.

Import ProtocolRun IndividualIAssertions.
Module IndividualITLBReadProtocol.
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
    initial lo_module_0_ports lo_module_0_stmts (5929%num) 1 (5767%num)
    r5929_decl_prefix r5929_decl_suffix nutcore_top_lookup r5929_decl_split r5929_decl_after r5929_pending_frame Initialize.
   exists state. split; first exact Root.
   split; left; [exact Current|exact Next].
 - move=> phase previous sample states view. exact (next_recorded field view).
 - move=> phase previous sample states view old. exact (current_safe field view old).
Qed.
Theorem generated_assert3 choices inputs result :
 generated_lo_run choices inputs = Some result -> supported_run Data choices inputs ->
 lo_assert_itlb_tlbExec_assert_2_3 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Protocol. have [state [Root Safe]] := run_safe _ _ _ Data Run Protocol.
 exact (check3 choices (R.observation_phase inputs) (C.final_state result) state Root Safe).
Qed.

Theorem generated_assert4 choices inputs result :
 generated_lo_run choices inputs = Some result -> supported_run Address choices inputs ->
 lo_assert_itlb_tlbExec_assert_1_4 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Protocol. have [state [Root Safe]] := run_safe _ _ _ Address Run Protocol.
 exact (check4 choices (R.observation_phase inputs) (C.final_state result) state Root Safe).
Qed.

Theorem generated_assert5 choices inputs result :
 generated_lo_run choices inputs = Some result -> supported_run Valid choices inputs ->
 lo_assert_itlb_tlbExec_assert_5 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Protocol. have [state [Root Safe]] := run_safe _ _ _ Valid Run Protocol.
 exact (check5 choices (R.observation_phase inputs) (C.final_state result) state Root Safe).
Qed.

End IndividualITLBReadProtocol.

Print Assumptions IndividualITLBReadProtocol.generated_assert3.
Print Assumptions IndividualITLBReadProtocol.generated_assert4.
Print Assumptions IndividualITLBReadProtocol.generated_assert5.
