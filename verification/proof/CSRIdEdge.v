From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel CSRIdBindings CSRIdConeBindings CSRIdSemantics
 ActualFlatEdgeView ActualRegisterLane X0ConnectionEquations ParameterizedRFTransitionCone.
Module CSRIdEdge.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module A := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module B := CSRIdBindings.CSRIdBindings.
Module K := CSRIdConeBindings.CSRIdConeBindings.
Module Z := CSRIdSemantics.CSRIdSemantics.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp LoFirrtl.type_of_fexpr.
(* This is the actual ordinary-edge preservation adapter. Initial is separate. *)
Lemma mhartid_edge_zero {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 Store.acc (41903%num) (L.lane_store view) = Z.zero64 ->
 Store.acc (41904%num) (L.lane_store view) = Z.zero64 ->
 Store.acc (9689%num) (L.lane_store view) = Z.zero64 ->
 Store.acc (41903%num) (C.next_registers (A.view_state view)) = Z.zero64 /\
 Store.acc (41904%num) (C.next_registers (A.view_state view)) = Z.zero64 /\
 Store.acc (9689%num) (C.next_registers (A.view_state view)) = Z.zero64 /\
 Store.acc (8696%num) (L.lane_store view) = [::true].
Proof.
 move=> Z41903 Z41904 Z9689.
 have Types id : List.In id K.mhartid_wires -> TE.vtyp id (A.view_types view) = Fuint 64.
 { move=> Member. apply L.lane_type_from_frame.
   - apply/eqP. exact (N.all_list_member _ _ _ _ K.mhartid_wire_types Member).
   - exact (N.all_list_member _ _ _ _ K.mhartid_wire_frames Member). }
 have Pending st : List.In st K.mhartid_statements -> List.In st (C.pending lo_module_0_stmts).
 { exact (K.mhartid_pending st). }
 have T7752 : TE.vtyp (7752%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mhartid_wires List.In]; tauto. }
 have T8249 : TE.vtyp (8249%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mhartid_wires List.In]; tauto. }
 have T8527 : TE.vtyp (8527%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mhartid_wires List.In]; tauto. }
 have T9005 : TE.vtyp (9005%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mhartid_wires List.In]; tauto. }
 have T9689 : TE.vtyp (9689%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mhartid_wires List.In]; tauto. }
 have T9690 : TE.vtyp (9690%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mhartid_wires List.In]; tauto. }
 have T9840 : TE.vtyp (9840%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mhartid_wires List.In]; tauto. }
 have T41656 : TE.vtyp (41656%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mhartid_wires List.In]; tauto. }
 have T41903 : TE.vtyp (41903%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mhartid_wires List.In]; tauto. }
 have T41904 : TE.vtyp (41904%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mhartid_wires List.In]; tauto. }
 have M21352 : List.In lo_module_0_stmt_21352 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have [T42027 Z42027] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (42027%num) (41904%num)
 (A.view_nodes view _ _ M21352) T41904 Z41904.
 have M21415 : List.In lo_module_0_stmt_21415 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have Z41656 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (41656%num) (42027%num)
 (A.view_connections view _ _ M21415) T41656 Z42027.
 have M21861 : List.In lo_module_0_stmt_21861 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have Z8249 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (8249%num) (41656%num)
 (A.view_connections view _ _ M21861) T8249 Z41656.
 have M56244 : List.In lo_module_0_stmt_56244 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have [T7751 Z7751] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (7751%num) (8249%num)
 (A.view_nodes view _ _ M56244) T8249 Z8249.
 have M56683 : List.In lo_module_0_stmt_56683 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have Z7752 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (7752%num) (7751%num)
 (A.view_connections view _ _ M56683) T7752 Z7751.
 have M55826 : List.In lo_module_0_stmt_55826 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have [T8526 Z8526] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (8526%num) (7752%num)
 (A.view_nodes view _ _ M55826) T7752 Z7752.
 have M55915 : List.In lo_module_0_stmt_55915 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have Z8527 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (8527%num) (8526%num)
 (A.view_connections view _ _ M55915) T8527 Z8526.
 have M54647 : List.In lo_module_0_stmt_54647 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have Z9690 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (9690%num) (9689%num)
 (A.view_connections view _ _ M54647) T9690 Z9689.
 have M44283 : List.In lo_module_0_stmt_44283 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have [T14576 Z14576] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (14576%num) (9690%num)
 (A.view_nodes view _ _ M44283) T9690 Z9690.
 have M51754 : List.In lo_module_0_stmt_51754 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have [T10201 Z10201] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (10201%num) (14576%num)
 (A.view_nodes view _ _ M51754) T14576 Z14576.
 have M54064 : List.In lo_module_0_stmt_54064 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have Z9840 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (9840%num) (10201%num)
 (A.view_connections view _ _ M54064) T9840 Z10201.
 have M54491 : List.In lo_module_0_stmt_54491 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have Z9005 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (9005%num) (9840%num)
 (A.view_connections view _ _ M54491) T9005 Z9840.
 have M54255 : List.In lo_module_0_stmt_54255 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have M54256 : List.In lo_module_0_stmt_54256 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have M55534 : List.In lo_module_0_stmt_55534 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mhartid_statements List.In]; tauto. }
 have [T10144 Z10144] := Z.literal_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (10144%num) (A.view_nodes view _ _ M54255).
 have [T9841 Z9841] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (9841%num) (10144%num) (A.view_nodes view _ _ M54256) T10144 Z10144.
 have Predicate := Z.equality_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (8696%num) (8527%num) (9005%num) (A.view_nodes view _ _ M55534) T8527 T9005 Z8527 Z9005.
 have [word41903 [Value41903 Next41903]] := L.lane_driver_value view (41903%num) 64 (41545%num)
 B.mhartid_dut_decl_prefix B.mhartid_dut_decl_suffix B.mhartid_dut_drive_prefix B.mhartid_dut_drive_suffix
 B.mhartid_dut_driver_body B.mhartid_dut_decl_split B.mhartid_dut_drive_split B.mhartid_dut_is_reg
 B.mhartid_dut_decl_before B.mhartid_dut_decl_after B.mhartid_dut_drive_after.
 rewrite (F.invalid_free_value B.mhartid_dut_driver_body choices phase [::] (F.ConnectionBody (41903%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value41903.
 have Driver41903 : C.value B.mhartid_dut_driver_body (L.lane_store view) (A.view_types view) = Z.zero64.
 { unfold B.mhartid_dut_driver_body.
   exact (Z.reset_hold_zero64 _ _ _ _ T41903 Z41903). }
 rewrite Driver41903 in Value41903. have Word41903 := Some_inj Value41903.
 rewrite -Word41903 Z.fit_zero64 in Next41903.
 have [word41904 [Value41904 Next41904]] := L.lane_driver_value view (41904%num) 64 (41545%num)
 B.mhartid_delay_decl_prefix B.mhartid_delay_decl_suffix B.mhartid_delay_drive_prefix B.mhartid_delay_drive_suffix
 B.mhartid_delay_driver_body B.mhartid_delay_decl_split B.mhartid_delay_drive_split B.mhartid_delay_is_reg
 B.mhartid_delay_decl_before B.mhartid_delay_decl_after B.mhartid_delay_drive_after.
 rewrite (F.invalid_free_value B.mhartid_delay_driver_body choices phase [::] (F.ConnectionBody (41904%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value41904.
 have Driver41904 : C.value B.mhartid_delay_driver_body (L.lane_store view) (A.view_types view) = Z.zero64.
 { unfold B.mhartid_delay_driver_body.
   exact Z41903. }
 rewrite Driver41904 in Value41904. have Word41904 := Some_inj Value41904.
 rewrite -Word41904 Z.fit_zero64 in Next41904.
 have [word9689 [Value9689 Next9689]] := L.lane_driver_value view (9689%num) 64 (8903%num)
 B.mhartid_reference_decl_prefix B.mhartid_reference_decl_suffix B.mhartid_reference_drive_prefix B.mhartid_reference_drive_suffix
 B.mhartid_reference_driver_body B.mhartid_reference_decl_split B.mhartid_reference_drive_split B.mhartid_reference_is_reg
 B.mhartid_reference_decl_before B.mhartid_reference_decl_after B.mhartid_reference_drive_after.
 rewrite (F.invalid_free_value B.mhartid_reference_driver_body choices phase [::] (F.ConnectionBody (9689%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value9689.
 have Driver9689 : C.value B.mhartid_reference_driver_body (L.lane_store view) (A.view_types view) = Z.zero64.
 { unfold B.mhartid_reference_driver_body.
   apply Z.mux_zero64; [exact T9841|exact T9840|exact Z9841|exact Z9840]. }
 rewrite Driver9689 in Value9689. have Word9689 := Some_inj Value9689.
 rewrite -Word9689 Z.fit_zero64 in Next9689.
 repeat split; assumption.
Qed.
(* This is the actual ordinary-edge preservation adapter. Initial is separate. *)
Lemma mimpid_edge_zero {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 Store.acc (41905%num) (L.lane_store view) = Z.zero64 ->
 Store.acc (41906%num) (L.lane_store view) = Z.zero64 ->
 Store.acc (9691%num) (L.lane_store view) = Z.zero64 ->
 Store.acc (41905%num) (C.next_registers (A.view_state view)) = Z.zero64 /\
 Store.acc (41906%num) (C.next_registers (A.view_state view)) = Z.zero64 /\
 Store.acc (9691%num) (C.next_registers (A.view_state view)) = Z.zero64 /\
 Store.acc (8698%num) (L.lane_store view) = [::true].
Proof.
 move=> Z41905 Z41906 Z9691.
 have Types id : List.In id K.mimpid_wires -> TE.vtyp id (A.view_types view) = Fuint 64.
 { move=> Member. apply L.lane_type_from_frame.
   - apply/eqP. exact (N.all_list_member _ _ _ _ K.mimpid_wire_types Member).
   - exact (N.all_list_member _ _ _ _ K.mimpid_wire_frames Member). }
 have Pending st : List.In st K.mimpid_statements -> List.In st (C.pending lo_module_0_stmts).
 { exact (K.mimpid_pending st). }
 have T7754 : TE.vtyp (7754%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mimpid_wires List.In]; tauto. }
 have T8250 : TE.vtyp (8250%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mimpid_wires List.In]; tauto. }
 have T8529 : TE.vtyp (8529%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mimpid_wires List.In]; tauto. }
 have T9008 : TE.vtyp (9008%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mimpid_wires List.In]; tauto. }
 have T9691 : TE.vtyp (9691%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mimpid_wires List.In]; tauto. }
 have T9692 : TE.vtyp (9692%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mimpid_wires List.In]; tauto. }
 have T9842 : TE.vtyp (9842%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mimpid_wires List.In]; tauto. }
 have T41657 : TE.vtyp (41657%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mimpid_wires List.In]; tauto. }
 have T41905 : TE.vtyp (41905%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mimpid_wires List.In]; tauto. }
 have T41906 : TE.vtyp (41906%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mimpid_wires List.In]; tauto. }
 have M21351 : List.In lo_module_0_stmt_21351 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have [T42028 Z42028] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (42028%num) (41906%num)
 (A.view_nodes view _ _ M21351) T41906 Z41906.
 have M21414 : List.In lo_module_0_stmt_21414 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have Z41657 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (41657%num) (42028%num)
 (A.view_connections view _ _ M21414) T41657 Z42028.
 have M21860 : List.In lo_module_0_stmt_21860 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have Z8250 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (8250%num) (41657%num)
 (A.view_connections view _ _ M21860) T8250 Z41657.
 have M56243 : List.In lo_module_0_stmt_56243 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have [T7753 Z7753] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (7753%num) (8250%num)
 (A.view_nodes view _ _ M56243) T8250 Z8250.
 have M56682 : List.In lo_module_0_stmt_56682 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have Z7754 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (7754%num) (7753%num)
 (A.view_connections view _ _ M56682) T7754 Z7753.
 have M55825 : List.In lo_module_0_stmt_55825 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have [T8528 Z8528] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (8528%num) (7754%num)
 (A.view_nodes view _ _ M55825) T7754 Z7754.
 have M55914 : List.In lo_module_0_stmt_55914 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have Z8529 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (8529%num) (8528%num)
 (A.view_connections view _ _ M55914) T8529 Z8528.
 have M54646 : List.In lo_module_0_stmt_54646 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have Z9692 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (9692%num) (9691%num)
 (A.view_connections view _ _ M54646) T9692 Z9691.
 have M44285 : List.In lo_module_0_stmt_44285 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have [T14577 Z14577] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (14577%num) (9692%num)
 (A.view_nodes view _ _ M44285) T9692 Z9692.
 have M51753 : List.In lo_module_0_stmt_51753 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have [T10202 Z10202] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (10202%num) (14577%num)
 (A.view_nodes view _ _ M51753) T14577 Z14577.
 have M54063 : List.In lo_module_0_stmt_54063 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have Z9842 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (9842%num) (10202%num)
 (A.view_connections view _ _ M54063) T9842 Z10202.
 have M54490 : List.In lo_module_0_stmt_54490 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have Z9008 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (9008%num) (9842%num)
 (A.view_connections view _ _ M54490) T9008 Z9842.
 have M54253 : List.In lo_module_0_stmt_54253 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have M54254 : List.In lo_module_0_stmt_54254 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have M55530 : List.In lo_module_0_stmt_55530 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mimpid_statements List.In]; tauto. }
 have [T10145 Z10145] := Z.literal_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (10145%num) (A.view_nodes view _ _ M54253).
 have [T9843 Z9843] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (9843%num) (10145%num) (A.view_nodes view _ _ M54254) T10145 Z10145.
 have Predicate := Z.equality_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (8698%num) (8529%num) (9008%num) (A.view_nodes view _ _ M55530) T8529 T9008 Z8529 Z9008.
 have [word41905 [Value41905 Next41905]] := L.lane_driver_value view (41905%num) 64 (41545%num)
 B.mimpid_dut_decl_prefix B.mimpid_dut_decl_suffix B.mimpid_dut_drive_prefix B.mimpid_dut_drive_suffix
 B.mimpid_dut_driver_body B.mimpid_dut_decl_split B.mimpid_dut_drive_split B.mimpid_dut_is_reg
 B.mimpid_dut_decl_before B.mimpid_dut_decl_after B.mimpid_dut_drive_after.
 rewrite (F.invalid_free_value B.mimpid_dut_driver_body choices phase [::] (F.ConnectionBody (41905%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value41905.
 have Driver41905 : C.value B.mimpid_dut_driver_body (L.lane_store view) (A.view_types view) = Z.zero64.
 { unfold B.mimpid_dut_driver_body.
   exact (Z.reset_hold_zero64 _ _ _ _ T41905 Z41905). }
 rewrite Driver41905 in Value41905. have Word41905 := Some_inj Value41905.
 rewrite -Word41905 Z.fit_zero64 in Next41905.
 have [word41906 [Value41906 Next41906]] := L.lane_driver_value view (41906%num) 64 (41545%num)
 B.mimpid_delay_decl_prefix B.mimpid_delay_decl_suffix B.mimpid_delay_drive_prefix B.mimpid_delay_drive_suffix
 B.mimpid_delay_driver_body B.mimpid_delay_decl_split B.mimpid_delay_drive_split B.mimpid_delay_is_reg
 B.mimpid_delay_decl_before B.mimpid_delay_decl_after B.mimpid_delay_drive_after.
 rewrite (F.invalid_free_value B.mimpid_delay_driver_body choices phase [::] (F.ConnectionBody (41906%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value41906.
 have Driver41906 : C.value B.mimpid_delay_driver_body (L.lane_store view) (A.view_types view) = Z.zero64.
 { unfold B.mimpid_delay_driver_body.
   exact Z41905. }
 rewrite Driver41906 in Value41906. have Word41906 := Some_inj Value41906.
 rewrite -Word41906 Z.fit_zero64 in Next41906.
 have [word9691 [Value9691 Next9691]] := L.lane_driver_value view (9691%num) 64 (8903%num)
 B.mimpid_reference_decl_prefix B.mimpid_reference_decl_suffix B.mimpid_reference_drive_prefix B.mimpid_reference_drive_suffix
 B.mimpid_reference_driver_body B.mimpid_reference_decl_split B.mimpid_reference_drive_split B.mimpid_reference_is_reg
 B.mimpid_reference_decl_before B.mimpid_reference_decl_after B.mimpid_reference_drive_after.
 rewrite (F.invalid_free_value B.mimpid_reference_driver_body choices phase [::] (F.ConnectionBody (9691%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value9691.
 have Driver9691 : C.value B.mimpid_reference_driver_body (L.lane_store view) (A.view_types view) = Z.zero64.
 { unfold B.mimpid_reference_driver_body.
   apply Z.mux_zero64; [exact T9843|exact T9842|exact Z9843|exact Z9842]. }
 rewrite Driver9691 in Value9691. have Word9691 := Some_inj Value9691.
 rewrite -Word9691 Z.fit_zero64 in Next9691.
 repeat split; assumption.
Qed.
(* This is the actual ordinary-edge preservation adapter. Initial is separate. *)
Lemma marchid_edge_zero {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 Store.acc (41907%num) (L.lane_store view) = Z.zero64 ->
 Store.acc (41908%num) (L.lane_store view) = Z.zero64 ->
 Store.acc (9693%num) (L.lane_store view) = Z.zero64 ->
 Store.acc (41907%num) (C.next_registers (A.view_state view)) = Z.zero64 /\
 Store.acc (41908%num) (C.next_registers (A.view_state view)) = Z.zero64 /\
 Store.acc (9693%num) (C.next_registers (A.view_state view)) = Z.zero64 /\
 Store.acc (8700%num) (L.lane_store view) = [::true].
Proof.
 move=> Z41907 Z41908 Z9693.
 have Types id : List.In id K.marchid_wires -> TE.vtyp id (A.view_types view) = Fuint 64.
 { move=> Member. apply L.lane_type_from_frame.
   - apply/eqP. exact (N.all_list_member _ _ _ _ K.marchid_wire_types Member).
   - exact (N.all_list_member _ _ _ _ K.marchid_wire_frames Member). }
 have Pending st : List.In st K.marchid_statements -> List.In st (C.pending lo_module_0_stmts).
 { exact (K.marchid_pending st). }
 have T7756 : TE.vtyp (7756%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.marchid_wires List.In]; tauto. }
 have T8251 : TE.vtyp (8251%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.marchid_wires List.In]; tauto. }
 have T8531 : TE.vtyp (8531%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.marchid_wires List.In]; tauto. }
 have T9011 : TE.vtyp (9011%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.marchid_wires List.In]; tauto. }
 have T9693 : TE.vtyp (9693%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.marchid_wires List.In]; tauto. }
 have T9694 : TE.vtyp (9694%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.marchid_wires List.In]; tauto. }
 have T9844 : TE.vtyp (9844%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.marchid_wires List.In]; tauto. }
 have T41658 : TE.vtyp (41658%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.marchid_wires List.In]; tauto. }
 have T41907 : TE.vtyp (41907%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.marchid_wires List.In]; tauto. }
 have T41908 : TE.vtyp (41908%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.marchid_wires List.In]; tauto. }
 have M21350 : List.In lo_module_0_stmt_21350 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have [T42029 Z42029] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (42029%num) (41908%num)
 (A.view_nodes view _ _ M21350) T41908 Z41908.
 have M21413 : List.In lo_module_0_stmt_21413 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have Z41658 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (41658%num) (42029%num)
 (A.view_connections view _ _ M21413) T41658 Z42029.
 have M21859 : List.In lo_module_0_stmt_21859 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have Z8251 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (8251%num) (41658%num)
 (A.view_connections view _ _ M21859) T8251 Z41658.
 have M56242 : List.In lo_module_0_stmt_56242 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have [T7755 Z7755] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (7755%num) (8251%num)
 (A.view_nodes view _ _ M56242) T8251 Z8251.
 have M56681 : List.In lo_module_0_stmt_56681 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have Z7756 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (7756%num) (7755%num)
 (A.view_connections view _ _ M56681) T7756 Z7755.
 have M55824 : List.In lo_module_0_stmt_55824 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have [T8530 Z8530] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (8530%num) (7756%num)
 (A.view_nodes view _ _ M55824) T7756 Z7756.
 have M55913 : List.In lo_module_0_stmt_55913 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have Z8531 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (8531%num) (8530%num)
 (A.view_connections view _ _ M55913) T8531 Z8530.
 have M54645 : List.In lo_module_0_stmt_54645 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have Z9694 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (9694%num) (9693%num)
 (A.view_connections view _ _ M54645) T9694 Z9693.
 have M44287 : List.In lo_module_0_stmt_44287 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have [T14578 Z14578] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (14578%num) (9694%num)
 (A.view_nodes view _ _ M44287) T9694 Z9694.
 have M51752 : List.In lo_module_0_stmt_51752 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have [T10203 Z10203] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (10203%num) (14578%num)
 (A.view_nodes view _ _ M51752) T14578 Z14578.
 have M54062 : List.In lo_module_0_stmt_54062 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have Z9844 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (9844%num) (10203%num)
 (A.view_connections view _ _ M54062) T9844 Z10203.
 have M54489 : List.In lo_module_0_stmt_54489 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have Z9011 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (9011%num) (9844%num)
 (A.view_connections view _ _ M54489) T9011 Z9844.
 have M54251 : List.In lo_module_0_stmt_54251 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have M54252 : List.In lo_module_0_stmt_54252 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have M55526 : List.In lo_module_0_stmt_55526 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.marchid_statements List.In]; tauto. }
 have [T10146 Z10146] := Z.literal_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (10146%num) (A.view_nodes view _ _ M54251).
 have [T9845 Z9845] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (9845%num) (10146%num) (A.view_nodes view _ _ M54252) T10146 Z10146.
 have Predicate := Z.equality_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (8700%num) (8531%num) (9011%num) (A.view_nodes view _ _ M55526) T8531 T9011 Z8531 Z9011.
 have [word41907 [Value41907 Next41907]] := L.lane_driver_value view (41907%num) 64 (41545%num)
 B.marchid_dut_decl_prefix B.marchid_dut_decl_suffix B.marchid_dut_drive_prefix B.marchid_dut_drive_suffix
 B.marchid_dut_driver_body B.marchid_dut_decl_split B.marchid_dut_drive_split B.marchid_dut_is_reg
 B.marchid_dut_decl_before B.marchid_dut_decl_after B.marchid_dut_drive_after.
 rewrite (F.invalid_free_value B.marchid_dut_driver_body choices phase [::] (F.ConnectionBody (41907%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value41907.
 have Driver41907 : C.value B.marchid_dut_driver_body (L.lane_store view) (A.view_types view) = Z.zero64.
 { unfold B.marchid_dut_driver_body.
   exact (Z.reset_hold_zero64 _ _ _ _ T41907 Z41907). }
 rewrite Driver41907 in Value41907. have Word41907 := Some_inj Value41907.
 rewrite -Word41907 Z.fit_zero64 in Next41907.
 have [word41908 [Value41908 Next41908]] := L.lane_driver_value view (41908%num) 64 (41545%num)
 B.marchid_delay_decl_prefix B.marchid_delay_decl_suffix B.marchid_delay_drive_prefix B.marchid_delay_drive_suffix
 B.marchid_delay_driver_body B.marchid_delay_decl_split B.marchid_delay_drive_split B.marchid_delay_is_reg
 B.marchid_delay_decl_before B.marchid_delay_decl_after B.marchid_delay_drive_after.
 rewrite (F.invalid_free_value B.marchid_delay_driver_body choices phase [::] (F.ConnectionBody (41908%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value41908.
 have Driver41908 : C.value B.marchid_delay_driver_body (L.lane_store view) (A.view_types view) = Z.zero64.
 { unfold B.marchid_delay_driver_body.
   exact Z41907. }
 rewrite Driver41908 in Value41908. have Word41908 := Some_inj Value41908.
 rewrite -Word41908 Z.fit_zero64 in Next41908.
 have [word9693 [Value9693 Next9693]] := L.lane_driver_value view (9693%num) 64 (8903%num)
 B.marchid_reference_decl_prefix B.marchid_reference_decl_suffix B.marchid_reference_drive_prefix B.marchid_reference_drive_suffix
 B.marchid_reference_driver_body B.marchid_reference_decl_split B.marchid_reference_drive_split B.marchid_reference_is_reg
 B.marchid_reference_decl_before B.marchid_reference_decl_after B.marchid_reference_drive_after.
 rewrite (F.invalid_free_value B.marchid_reference_driver_body choices phase [::] (F.ConnectionBody (9693%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value9693.
 have Driver9693 : C.value B.marchid_reference_driver_body (L.lane_store view) (A.view_types view) = Z.zero64.
 { unfold B.marchid_reference_driver_body.
   apply Z.mux_zero64; [exact T9845|exact T9844|exact Z9845|exact Z9844]. }
 rewrite Driver9693 in Value9693. have Word9693 := Some_inj Value9693.
 rewrite -Word9693 Z.fit_zero64 in Next9693.
 repeat split; assumption.
Qed.
(* This is the actual ordinary-edge preservation adapter. Initial is separate. *)
Lemma mvendorid_edge_zero {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 Store.acc (41909%num) (L.lane_store view) = Z.zero64 ->
 Store.acc (41910%num) (L.lane_store view) = Z.zero64 ->
 Store.acc (9695%num) (L.lane_store view) = Z.zero64 ->
 Store.acc (41909%num) (C.next_registers (A.view_state view)) = Z.zero64 /\
 Store.acc (41910%num) (C.next_registers (A.view_state view)) = Z.zero64 /\
 Store.acc (9695%num) (C.next_registers (A.view_state view)) = Z.zero64 /\
 Store.acc (8702%num) (L.lane_store view) = [::true].
Proof.
 move=> Z41909 Z41910 Z9695.
 have Types id : List.In id K.mvendorid_wires -> TE.vtyp id (A.view_types view) = Fuint 64.
 { move=> Member. apply L.lane_type_from_frame.
   - apply/eqP. exact (N.all_list_member _ _ _ _ K.mvendorid_wire_types Member).
   - exact (N.all_list_member _ _ _ _ K.mvendorid_wire_frames Member). }
 have Pending st : List.In st K.mvendorid_statements -> List.In st (C.pending lo_module_0_stmts).
 { exact (K.mvendorid_pending st). }
 have T7758 : TE.vtyp (7758%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mvendorid_wires List.In]; tauto. }
 have T8252 : TE.vtyp (8252%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mvendorid_wires List.In]; tauto. }
 have T8533 : TE.vtyp (8533%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mvendorid_wires List.In]; tauto. }
 have T9014 : TE.vtyp (9014%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mvendorid_wires List.In]; tauto. }
 have T9695 : TE.vtyp (9695%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mvendorid_wires List.In]; tauto. }
 have T9696 : TE.vtyp (9696%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mvendorid_wires List.In]; tauto. }
 have T9846 : TE.vtyp (9846%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mvendorid_wires List.In]; tauto. }
 have T41659 : TE.vtyp (41659%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mvendorid_wires List.In]; tauto. }
 have T41909 : TE.vtyp (41909%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mvendorid_wires List.In]; tauto. }
 have T41910 : TE.vtyp (41910%num) (A.view_types view) = Fuint 64.
 { apply Types. cbn [K.mvendorid_wires List.In]; tauto. }
 have M21349 : List.In lo_module_0_stmt_21349 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have [T42030 Z42030] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (42030%num) (41910%num)
 (A.view_nodes view _ _ M21349) T41910 Z41910.
 have M21412 : List.In lo_module_0_stmt_21412 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have Z41659 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (41659%num) (42030%num)
 (A.view_connections view _ _ M21412) T41659 Z42030.
 have M21858 : List.In lo_module_0_stmt_21858 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have Z8252 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (8252%num) (41659%num)
 (A.view_connections view _ _ M21858) T8252 Z41659.
 have M56241 : List.In lo_module_0_stmt_56241 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have [T7757 Z7757] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (7757%num) (8252%num)
 (A.view_nodes view _ _ M56241) T8252 Z8252.
 have M56680 : List.In lo_module_0_stmt_56680 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have Z7758 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (7758%num) (7757%num)
 (A.view_connections view _ _ M56680) T7758 Z7757.
 have M55823 : List.In lo_module_0_stmt_55823 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have [T8532 Z8532] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (8532%num) (7758%num)
 (A.view_nodes view _ _ M55823) T7758 Z7758.
 have M55912 : List.In lo_module_0_stmt_55912 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have Z8533 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (8533%num) (8532%num)
 (A.view_connections view _ _ M55912) T8533 Z8532.
 have M54644 : List.In lo_module_0_stmt_54644 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have Z9696 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (9696%num) (9695%num)
 (A.view_connections view _ _ M54644) T9696 Z9695.
 have M44289 : List.In lo_module_0_stmt_44289 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have [T14579 Z14579] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (14579%num) (9696%num)
 (A.view_nodes view _ _ M44289) T9696 Z9696.
 have M51751 : List.In lo_module_0_stmt_51751 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have [T10204 Z10204] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (10204%num) (14579%num)
 (A.view_nodes view _ _ M51751) T14579 Z14579.
 have M54061 : List.In lo_module_0_stmt_54061 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have Z9846 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (9846%num) (10204%num)
 (A.view_connections view _ _ M54061) T9846 Z10204.
 have M54488 : List.In lo_module_0_stmt_54488 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have Z9014 := Z.alias_connection_zero choices phase [::] (A.view_types view) (L.lane_store view) (9014%num) (9846%num)
 (A.view_connections view _ _ M54488) T9014 Z9846.
 have M54249 : List.In lo_module_0_stmt_54249 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have M54250 : List.In lo_module_0_stmt_54250 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have M55522 : List.In lo_module_0_stmt_55522 (C.pending lo_module_0_stmts).
 { apply Pending. cbn [K.mvendorid_statements List.In]; tauto. }
 have [T10147 Z10147] := Z.literal_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (10147%num) (A.view_nodes view _ _ M54249).
 have [T9847 Z9847] := Z.alias_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (9847%num) (10147%num) (A.view_nodes view _ _ M54250) T10147 Z10147.
 have Predicate := Z.equality_node_zero choices phase [::] (A.view_types view) (L.lane_store view) (8702%num) (8533%num) (9014%num) (A.view_nodes view _ _ M55522) T8533 T9014 Z8533 Z9014.
 have [word41909 [Value41909 Next41909]] := L.lane_driver_value view (41909%num) 64 (41545%num)
 B.mvendorid_dut_decl_prefix B.mvendorid_dut_decl_suffix B.mvendorid_dut_drive_prefix B.mvendorid_dut_drive_suffix
 B.mvendorid_dut_driver_body B.mvendorid_dut_decl_split B.mvendorid_dut_drive_split B.mvendorid_dut_is_reg
 B.mvendorid_dut_decl_before B.mvendorid_dut_decl_after B.mvendorid_dut_drive_after.
 rewrite (F.invalid_free_value B.mvendorid_dut_driver_body choices phase [::] (F.ConnectionBody (41909%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value41909.
 have Driver41909 : C.value B.mvendorid_dut_driver_body (L.lane_store view) (A.view_types view) = Z.zero64.
 { unfold B.mvendorid_dut_driver_body.
   exact (Z.reset_hold_zero64 _ _ _ _ T41909 Z41909). }
 rewrite Driver41909 in Value41909. have Word41909 := Some_inj Value41909.
 rewrite -Word41909 Z.fit_zero64 in Next41909.
 have [word41910 [Value41910 Next41910]] := L.lane_driver_value view (41910%num) 64 (41545%num)
 B.mvendorid_delay_decl_prefix B.mvendorid_delay_decl_suffix B.mvendorid_delay_drive_prefix B.mvendorid_delay_drive_suffix
 B.mvendorid_delay_driver_body B.mvendorid_delay_decl_split B.mvendorid_delay_drive_split B.mvendorid_delay_is_reg
 B.mvendorid_delay_decl_before B.mvendorid_delay_decl_after B.mvendorid_delay_drive_after.
 rewrite (F.invalid_free_value B.mvendorid_delay_driver_body choices phase [::] (F.ConnectionBody (41910%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value41910.
 have Driver41910 : C.value B.mvendorid_delay_driver_body (L.lane_store view) (A.view_types view) = Z.zero64.
 { unfold B.mvendorid_delay_driver_body.
   exact Z41909. }
 rewrite Driver41910 in Value41910. have Word41910 := Some_inj Value41910.
 rewrite -Word41910 Z.fit_zero64 in Next41910.
 have [word9695 [Value9695 Next9695]] := L.lane_driver_value view (9695%num) 64 (8903%num)
 B.mvendorid_reference_decl_prefix B.mvendorid_reference_decl_suffix B.mvendorid_reference_drive_prefix B.mvendorid_reference_drive_suffix
 B.mvendorid_reference_driver_body B.mvendorid_reference_decl_split B.mvendorid_reference_drive_split B.mvendorid_reference_is_reg
 B.mvendorid_reference_decl_before B.mvendorid_reference_decl_after B.mvendorid_reference_drive_after.
 rewrite (F.invalid_free_value B.mvendorid_reference_driver_body choices phase [::] (F.ConnectionBody (9695%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value9695.
 have Driver9695 : C.value B.mvendorid_reference_driver_body (L.lane_store view) (A.view_types view) = Z.zero64.
 { unfold B.mvendorid_reference_driver_body.
   apply Z.mux_zero64; [exact T9847|exact T9846|exact Z9847|exact Z9846]. }
 rewrite Driver9695 in Value9695. have Word9695 := Some_inj Value9695.
 rewrite -Word9695 Z.fit_zero64 in Next9695.
 repeat split; assumption.
Qed.
End CSRIdEdge.
