From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr
 LoFormalCircuit LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel ActualFlatEdgeView LoRFRegisterFacts LoRFInitializationFacts
 TLBRegisterProjection X0ConnectionEquations OriginalX0Assertion RFWriteCone
 DUTAdd64SelectionTypes ALUWritebackPipelineContracts.
Module ActualRegisterLane.
Definition lane_store {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :=
 LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Lemma lane_type_from_frame {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 TE.vtyp identifier (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) = typ ->
 all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier) lo_module_0_stmts = true ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = typ.
Proof.
 move=> Initial Full.
 have Outside := DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.node_frame_pending identifier lo_module_0_stmts Full.
 have Frame : TE.find identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = TE.find identifier (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact (ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact Outside]. }
 have Typed := type_find_congruence _ _ _ Frame. by rewrite Typed Initial.
Qed.
Lemma lane_reference_connection {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp sink (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint width ->
 Store.acc sink (lane_store view) = LoCircuit.LoCircuit.fit (Fuint width) (Store.acc source (lane_store view)).
Proof.
 move=> Member Typ.
 have [word [Value Sink]] := ActualFlatEdgeView.ActualFlatEdgeView.view_connections view sink (@Eref VarOrder.T source) Member.
 change (Some (Store.acc source (lane_store view)) = Some word) in Value.
 have Word := Some_inj Value. rewrite -Word Typ in Sink. exact Sink.
Qed.
Lemma lane_driver_value {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier width clk decl_prefix decl_suffix drive_prefix drive_suffix body :
 lo_module_0_stmts = decl_prefix ++ @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::decl_suffix ->
 lo_module_0_stmts = drive_prefix ++ @Sfcnct VarOrder.T identifier body::drive_suffix ->
 identifier \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts ->
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_prefix = true -> all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_suffix = true ->
 all (register_outside identifier) drive_suffix = true ->
 exists word, LoFormalExpr.LoFormalExpr.formal_value choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody identifier) body (lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Some word /\
 Store.acc identifier (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint width) word.
Proof.
 move=> Declaration Driver Member Before After Tail.
 have Drives := ActualFlatEdgeView.ActualFlatEdgeView.view_drives view. rewrite {1}Driver in Drives.
 have [word [Ready [Value Raw]]] := register_drives_connection_projection choices phase [::]
 drive_prefix drive_suffix (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) (ActualFlatEdgeView.ActualFlatEdgeView.view_known view) (lane_store view)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualFlatEdgeView.ActualFlatEdgeView.view_initial_regs view) (ActualFlatEdgeView.ActualFlatEdgeView.view_raw_regs view) identifier body Member Tail Drives.
 have Fits := ActualFlatEdgeView.ActualFlatEdgeView.view_fits view. rewrite Declaration in Fits.
 have Next := LoRFRegisterFacts.LoRFRegisterFacts.reset_and_fit_inactive_self choices phase [::] decl_prefix decl_suffix (ActualFlatEdgeView.ActualFlatEdgeView.view_known view)
 (lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualFlatEdgeView.ActualFlatEdgeView.view_raw_regs view) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) identifier width clk Before After Fits.
 exists word. split; first exact Value. by rewrite Next Raw.
Qed.
Lemma lane_enabled_capture {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier width clk node enable source decl_prefix decl_suffix drive_prefix drive_suffix :
 lo_module_0_stmts = decl_prefix ++ @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::decl_suffix ->
 lo_module_0_stmts = drive_prefix ++ @Sfcnct VarOrder.T identifier (@Eref VarOrder.T node)::drive_suffix ->
 identifier \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts ->
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_prefix = true -> all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_suffix = true ->
 all (register_outside identifier) drive_suffix = true ->
 List.In (@Snode VarOrder.T node (@Emux VarOrder.T (@Eref VarOrder.T enable)
 (@Eref VarOrder.T source) (@Eref VarOrder.T identifier))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint width -> TE.vtyp source (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint width ->
 is_zero (Store.acc enable (lane_store view)) = false ->
 Store.acc identifier (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint width) (Store.acc source (lane_store view)).
Proof.
 move=> Declaration Driver Member Before After Tail Node RegisterType SourceType Enable.
 have [word [Value Next]] := lane_driver_value view identifier width clk decl_prefix decl_suffix drive_prefix drive_suffix
 (@Eref VarOrder.T node) Declaration Driver Member Before After Tail.
 change (Some (Store.acc node (lane_store view)) = Some word) in Value.
 have Word := Some_inj Value. rewrite -Word in Next.
 have Equation := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view node _ Node.
 have [Typ Sink] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (lane_store view) _ _ Equation Logic.eq_refl.
 rewrite RFWriteCone.RFWriteCone.value_mux in Sink. cbn [LoFirrtl.type_of_fexpr] in Sink.
 rewrite SourceType RegisterType !RFWriteCone.RFWriteCone.value_ref Enable maxnn Nat.max_id subnn zext0 in Sink.
 rewrite Next Sink. apply ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Lemma lane_current_carry {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier width clk decl_prefix decl_suffix old_state :
 LoCircuit.LoCircuit.state_at [::] previous = Some old_state ->
 lo_module_0_stmts = decl_prefix ++ @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::decl_suffix ->
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_suffix = true ->
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets identifier) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true ->
 Store.acc identifier (lane_store view) = Store.acc identifier (LoCircuit.LoCircuit.next_registers old_state).
Proof.
 move=> Previous Declaration After Outside.
 have Initialize := ActualFlatEdgeView.ActualFlatEdgeView.view_initialize view. rewrite Previous Declaration in Initialize.
 have [Initialized _] := LoRFInitializationFacts.LoRFInitializationFacts.initialize_inactive_self_held choices phase [::] decl_prefix decl_suffix old_state
 _ _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_initial_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_initial_regs view) identifier width clk After Initialize.
 have Frame : Store.acc identifier (lane_store view) = Store.acc identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_initial_store view).
 { eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; [exact (ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact Outside]. }
 by rewrite Frame Initialized.
Qed.
Print Assumptions lane_enabled_capture.
Print Assumptions lane_current_carry.
End ActualRegisterLane.
