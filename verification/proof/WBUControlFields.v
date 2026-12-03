From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane WBUControlBindings
 LoRFRegisterFacts X0ConnectionEquations OriginalX0Assertion ALUWritebackPipelineContracts.
Module WBUControlFields.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma control_type {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In (identifier,Fuint width) WBUControlBindings.WBUControlBindings.control_frontier -> TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint width.
Proof.
 move=> Member.
 have Initial := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ WBUControlBindings.WBUControlBindings.control_initial_types Member.
 have Full := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ WBUControlBindings.WBUControlBindings.control_node_frame Member.
 cbn [fst snd] in Initial,Full. move/eqP: Initial => Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier (Fuint width) Initial Full).
Qed.
Ltac control_member := cbn [WBUControlBindings.WBUControlBindings.control_equation_statements List.In]; tauto.
Ltac control_type := apply control_type; cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto.
Lemma control_reference {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) WBUControlBindings.WBUControlBindings.control_equation_statements ->
 List.In (sink,Fuint width) WBUControlBindings.WBUControlBindings.control_frontier ->
 Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint width) (Store.acc source (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Frontier.
 apply (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source width); [exact (WBUControlBindings.WBUControlBindings.control_equation_pending _ Member)|].
 exact (control_type view _ _ Frontier).
Qed.
Ltac control_ref := apply control_reference; [control_member|cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto].
Lemma capture_fu {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (7484%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc (7967%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7484%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 by control_type.
 have SourceType : TE.vtyp (8276%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 by control_type.
 have Node : List.In (@Snode VarOrder.T (7483%num) (@Emux VarOrder.T (@Eref VarOrder.T (8256%num))
 (@Eref VarOrder.T (8276%num)) (@Eref VarOrder.T (7484%num)))) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply WBUControlBindings.WBUControlBindings.control_equation_pending. control_member. }
 have Next := ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7484%num) 3 (1298%num) (7483%num) (8256%num) (8276%num)
 WBUControlBindings.WBUControlBindings.fu_decl_prefix WBUControlBindings.WBUControlBindings.fu_decl_suffix WBUControlBindings.WBUControlBindings.fu_drive_prefix WBUControlBindings.WBUControlBindings.fu_drive_suffix
 WBUControlBindings.WBUControlBindings.fu_decl_split WBUControlBindings.WBUControlBindings.fu_drive_split WBUControlBindings.WBUControlBindings.fu_reg_member WBUControlBindings.WBUControlBindings.fu_decl_before WBUControlBindings.WBUControlBindings.fu_decl_after WBUControlBindings.WBUControlBindings.fu_drive_after
 Node RegisterType SourceType Enable.
 have Source : Store.acc (8276%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc (7967%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) by control_ref.
 by rewrite Next Source ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Lemma capture_dest {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (7474%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (7962%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7474%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 by control_type.
 have SourceType : TE.vtyp (8271%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 by control_type.
 have Node : List.In (@Snode VarOrder.T (7473%num) (@Emux VarOrder.T (@Eref VarOrder.T (8256%num))
 (@Eref VarOrder.T (8271%num)) (@Eref VarOrder.T (7474%num)))) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply WBUControlBindings.WBUControlBindings.control_equation_pending. control_member. }
 have Next := ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7474%num) 5 (1298%num) (7473%num) (8256%num) (8271%num)
 WBUControlBindings.WBUControlBindings.dest_decl_prefix WBUControlBindings.WBUControlBindings.dest_decl_suffix WBUControlBindings.WBUControlBindings.dest_drive_prefix WBUControlBindings.WBUControlBindings.dest_drive_suffix
 WBUControlBindings.WBUControlBindings.dest_decl_split WBUControlBindings.WBUControlBindings.dest_drive_split WBUControlBindings.WBUControlBindings.dest_reg_member WBUControlBindings.WBUControlBindings.dest_decl_before WBUControlBindings.WBUControlBindings.dest_decl_after WBUControlBindings.WBUControlBindings.dest_drive_after
 Node RegisterType SourceType Enable.
 have Source : Store.acc (8271%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (7962%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) by control_ref.
 by rewrite Next Source ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Lemma capture_wen {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (7476%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (41698%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7476%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by control_type.
 have SourceType : TE.vtyp (8272%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by control_type.
 have Node : List.In (@Snode VarOrder.T (7475%num) (@Emux VarOrder.T (@Eref VarOrder.T (8256%num))
 (@Eref VarOrder.T (8272%num)) (@Eref VarOrder.T (7476%num)))) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply WBUControlBindings.WBUControlBindings.control_equation_pending. control_member. }
 have Next := ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7476%num) 1 (1298%num) (7475%num) (8256%num) (8272%num)
 WBUControlBindings.WBUControlBindings.wen_decl_prefix WBUControlBindings.WBUControlBindings.wen_decl_suffix WBUControlBindings.WBUControlBindings.wen_drive_prefix WBUControlBindings.WBUControlBindings.wen_drive_suffix
 WBUControlBindings.WBUControlBindings.wen_decl_split WBUControlBindings.WBUControlBindings.wen_drive_split WBUControlBindings.WBUControlBindings.wen_reg_member WBUControlBindings.WBUControlBindings.wen_decl_before WBUControlBindings.WBUControlBindings.wen_decl_after WBUControlBindings.WBUControlBindings.wen_drive_after
 Node RegisterType SourceType Enable.
 have Source : Store.acc (8272%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (41698%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) by control_ref.
 by rewrite Next Source ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Lemma observed_fu {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7879%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc (7484%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. control_ref. Qed.
Lemma observed_dest {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8027%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (7474%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have C0 : Store.acc (7874%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (7474%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) by control_ref.
 have C1 : Store.acc (8026%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (7874%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) by control_ref.
 have C2 : Store.acc (8027%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (8026%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) by control_ref.
 by rewrite C2 C1 C0 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Lemma observed_wen_payload {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7875%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7476%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. control_ref. Qed.
Lemma control_fields_two_views choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store before)) = false ->
 Store.acc (7879%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc (7967%num) (ActualRegisterLane.ActualRegisterLane.lane_store before)) /\
 Store.acc (8027%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (7962%num) (ActualRegisterLane.ActualRegisterLane.lane_store before)) /\
 Store.acc (7875%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (41698%num) (ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
have Carry_fu := ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7484%num) 3 (1298%num) WBUControlBindings.WBUControlBindings.fu_decl_prefix WBUControlBindings.WBUControlBindings.fu_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before) WBUControlBindings.WBUControlBindings.fu_decl_split WBUControlBindings.WBUControlBindings.fu_decl_after WBUControlBindings.WBUControlBindings.fu_pending_frame.
 have Next_fu := capture_fu before Enable.
have Carry_dest := ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7474%num) 5 (1298%num) WBUControlBindings.WBUControlBindings.dest_decl_prefix WBUControlBindings.WBUControlBindings.dest_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before) WBUControlBindings.WBUControlBindings.dest_decl_split WBUControlBindings.WBUControlBindings.dest_decl_after WBUControlBindings.WBUControlBindings.dest_pending_frame.
 have Next_dest := capture_dest before Enable.
have Carry_wen := ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7476%num) 1 (1298%num) WBUControlBindings.WBUControlBindings.wen_decl_prefix WBUControlBindings.WBUControlBindings.wen_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before) WBUControlBindings.WBUControlBindings.wen_decl_split WBUControlBindings.WBUControlBindings.wen_decl_after WBUControlBindings.WBUControlBindings.wen_pending_frame.
 have Next_wen := capture_wen before Enable.
split.
 - by rewrite observed_fu Carry_fu Next_fu ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 - split.
   + by rewrite observed_dest Carry_dest Next_dest ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
   + by rewrite observed_wen_payload Carry_wen Next_wen ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions control_fields_two_views.
End WBUControlFields.
