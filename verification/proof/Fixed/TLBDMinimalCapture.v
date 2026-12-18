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

From NutFixed Require Import TLBDIndividualProof TLBReadFieldPolicy.
Module TLBDMinimalCapture.
Import TLBReadMuxGeneral.TLBReadMuxGeneral.
Record facts (s:Store.t) (te:TE.env):Prop := Facts {
 fire_type:TE.vtyp (4282%num) te=Fuint 1;
 input_data_type:TE.vtyp (3605%num) te=Fuint 64;
 input_addr_type:TE.vtyp (3649%num) te=Fuint 32;
 report_data_type:TE.vtyp (4275%num) te=Fuint 64;
 report_addr_type:TE.vtyp (4278%num) te=Fuint 64;
 report_valid_type:TE.vtyp (4280%num) te=Fuint 1;
 fire_width:size (Store.acc (4282%num) s)= 1;
 input_addr_width:size (Store.acc (3649%num) s)= 32;
 data_formula:Store.acc (4275%num) s=(if selected s then C.fit (Fuint 64) (Store.acc (3605%num) s) else zeros 64);
 address_formula:Store.acc (4278%num) s=(if selected s then zext 32 (Store.acc (3649%num) s) else zeros 64);
 valid_formula:Store.acc (4280%num) s=[::selected s]
}.
Theorem ports {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states):facts (lane_store view) (view_types view).
Proof.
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
 have [Data [Address Valid]]:=Captured.
 have [FireType FireValue]:=node_legacy choices phase [::] (view_types view)
   (lane_store view) _ _ N4282 Logic.eq_refl.
 have FireWidth:size (Store.acc (4282%num) (lane_store view))= 1.
 { by rewrite FireValue -FireType T4282 fit_uint_low size_low. }
 constructor;assumption.
Qed.
Theorem necessary field {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states):
 IndividualDEdge.recorded field (C.next_registers (view_state view)) ->
 IndividualDEdge.response_ok field (lane_store view).
Proof.
 move=> Recorded Reset Fire.
 have [T4282 T3605 T3649 T4275 T4278 T4280 FireWidth Width DataValue AddressValue ValidValue]:=ports view.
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
 rewrite Reset !zext0 in Next4227 Next4274 Next4276 Next4277 Next4279 Next4281.
 change (Store.acc (4227%num) (C.next_registers (view_state view))=C.fit (Fuint 1) (Store.acc (4282%num) (lane_store view))) in Next4227.
 change (Store.acc (4274%num) (C.next_registers (view_state view))=C.fit (Fuint 64) (Store.acc (3605%num) (lane_store view))) in Next4274.
 change (Store.acc (4276%num) (C.next_registers (view_state view))=C.fit (Fuint 64) (Store.acc (4275%num) (lane_store view))) in Next4276.
 change (Store.acc (4277%num) (C.next_registers (view_state view))=C.fit (Fuint 32) (Store.acc (3649%num) (lane_store view))) in Next4277.
 change (Store.acc (4279%num) (C.next_registers (view_state view))=C.fit (Fuint 64) (Store.acc (4278%num) (lane_store view))) in Next4279.
 change (Store.acc (4281%num) (C.next_registers (view_state view))=C.fit (Fuint 1) (Store.acc (4280%num) (lane_store view))) in Next4281.
 unfold IndividualDEdge.recorded in Recorded.
 destruct Recorded as [Off|Match].
 - rewrite Next4227 (fit_at_width _ _ FireWidth) in Off.
   by rewrite Off in Fire.
 - destruct field.
   + case Selected:(selected (lane_store view));first by left.
     right. rewrite Next4276 Next4274 DataValue Selected in Match.
     change (zeros 64=C.fit (Fuint 64) (Store.acc (3605%num) (lane_store view))) in Match.
     symmetry. exact Match.
   + case Selected:(selected (lane_store view));first by left.
     right. case:Match=>Address _.
     rewrite Next4279 Next4277 AddressValue Selected (fit_at_width _ _ Width) in Address.
     change (zeros 64=zext 32 (Store.acc (3649%num) (lane_store view))) in Address.
     symmetry. exact Address.
   + rewrite Next4281 ValidValue in Match.
     change ([::selected (lane_store view)]=[::true]) in Match.
     by move:Match=>[= E].
Qed.
Theorem capture_iff field {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states):
 IndividualDEdge.recorded field (C.next_registers (view_state view)) <->
 IndividualDEdge.response_ok field (lane_store view).
Proof.
 split;[exact (necessary field view)|exact (IndividualDEdge.next_recorded field view)].
Qed.
End TLBDMinimalCapture.
Print Assumptions TLBDMinimalCapture.necessary.
Print Assumptions TLBDMinimalCapture.capture_iff.
