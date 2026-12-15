From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs
 OriginalX0Assertion OriginalALUAssertion DUTAdd64Cone DUTAdd64Membership DUTAdd64Evaluation DUTAdd64Types DUTAdd64Connections DUTAdd64SelectionEvaluation DUTAdd64OutputTypes DUTAdd64OutputConnection DUTAdd64TypeSelectionBridge DUTAdd64SelectionTypes.
Strategy -100 [nut_initial_known nut_pending].
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids TE.vtyp.
Theorem add64_evaluation_with_selection choices phase previous sample resetting states :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 exists state types, OX_C.state_at [::] states = Some state /\
 OX_X.final_connection_equation choices phase [::] types (OX_C.current_values state) (41695%num)
 (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (45568%num))) /\
 TE.vtyp (41695%num) types = Fuint 64 /\
 NutProof.DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.add64_required_types types /\
 add64_selection_equations choices phase types (OX_C.current_values state) /\
 dut_add64_driver_equations choices phase [::] types (OX_C.current_values state) /\
 (forall identifier typ, List.In (identifier,typ) add64_runtime_wires -> TE.vtyp identifier types = typ) /\
 size (Store.acc (41619%num) (OX_C.current_values state)) = 64%nat /\
 size (Store.acc (41618%num) (OX_C.current_values state)) = 64%nat.
Proof.
 move=> Run.
 have Valid : OX_C.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact x0_top_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample (NSC.reg_ids lo_module_0_stmts)) as Transport.
 specialize (Transport x0_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known).
 rename Transport into Disjoint.
 have [state [Root Snapshot]] := OX_S.eval_module_settlement_snapshot choices phase 1
 [::lo_module_0] (0%num) [::] previous sample resetting states Run.
 destruct Snapshot as [actual_ports [actual_statements [initial_store [initial_regs
 [final_types [final_known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite x0_top_lookup in Actual.
 have ModuleEqual := Some_inj Actual.
 have PortsEqual := f_equal (fun m : OX_C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) ModuleEqual.
 have StatementsEqual := f_equal (fun m : OX_C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) ModuleEqual.
 cbn in PortsEqual,StatementsEqual. subst actual_ports actual_statements.
 have WireTypes identifier typ : List.In (identifier,typ) add64_runtime_wires -> TE.vtyp identifier final_types = typ.
 { move=> Member.
   have Initial := OX_N.all_list_member _ _ _ _ add64_runtime_initial_types Member.
   have Outside := OX_N.all_list_member _ _ _ _ add64_runtime_outside_pending Member.
   cbn [OX_T.wire_initial_check] in Initial. move/eqP: Initial => Initial.
   have Frame : TE.find identifier final_types = TE.find identifier (OX_C.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply OX_X.x0_settle_type_frame; [exact Settle|exact Outside]. }
   have Converted := type_find_congruence identifier _ _ Frame.
   by rewrite Converted Initial. }
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (OX_C.pending lo_module_0_stmts) ->
 OX_N.final_node_equation choices phase [::] final_types (OX_C.current_values state) sink body.
 { move=> Member. eapply OX_N.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Connections sink body : List.In (@Sfcnct VarOrder.T sink body) (OX_C.pending lo_module_0_stmts) ->
 OX_X.final_connection_equation choices phase [::] final_types (OX_C.current_values state) sink body.
 { move=> Member. eapply OX_X.successful_settle_connection_equations; eassumption || exact nut_pending_targets_nodup. }
 have OutputType : TE.vtyp (41695%num) final_types = Fuint 64.
 { have Member : List.In (41695%num,Fuint 64) add64_output_wires by left.
   have Initial := OX_N.all_list_member _ _ _ _ add64_output_initial_types Member.
   have Outside := OX_N.all_list_member _ _ _ _ add64_output_outside_pending Member.
   cbn [OX_T.wire_initial_check] in Initial. move/eqP: Initial => Initial.
   have Frame : TE.find (41695%num) final_types = TE.find (41695%num) (OX_C.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply OX_X.x0_settle_type_frame; [exact Settle|exact Outside]. }
   by rewrite (type_find_congruence _ _ _ Frame) Initial. }
 exists state,final_types. split; first exact Root.
 split.
 { apply Connections. apply add64_output_connection_pending.
   change (List.In lo_module_0_stmt_17349 add64_output_connections). by left. }
 split; first exact OutputType.
 have Selection : add64_selection_equations choices phase final_types (OX_C.current_values state).
 { unfold add64_selection_equations. apply List.Forall_forall.
   move=> statement Member.
   have [sink [body Equal]] := add64_selection_node statement Member.
   subst statement. change (OX_N.final_node_equation choices phase [::] final_types (OX_C.current_values state) sink body).
   apply Nodes. apply snode_is_pending. exact (add64_selection_member _ Member). }
 split.
 { eapply NutProof.DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.add64_selection_types.
   - eapply NutProof.DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.add64_frontier_from_settle. exact Settle.
   - exact (add64_selection_has_type_equations _ _ _ _ Selection). }
 split; first exact Selection.

 split.
 -
 unfold dut_add64_driver_equations. apply List.Forall_forall.
 move=> statement Member. have [sink [body Equal]] := add64_member_node statement Member.
 subst statement. change (OX_N.final_node_equation choices phase [::] final_types (OX_C.current_values state) sink body).
 apply Nodes. apply snode_is_pending. exact (add64_member_actual _ Member).
 - split; first exact WireTypes.
   split.
   + eapply add64_connection_width with (body := @Eref VarOrder.T (41415%num)).
     * apply Connections. apply add64_connection_pending. cbn [add64_connections List.In]. tauto.
     * apply WireTypes. cbn [add64_runtime_wires List.In]. tauto.
   + eapply add64_connection_width with (body := @Eref VarOrder.T (41413%num)).
     * apply Connections. apply add64_connection_pending. cbn [add64_connections List.In]. tauto.
     * apply WireTypes. cbn [add64_runtime_wires List.In]. tauto.
Qed.
Print Assumptions add64_evaluation_with_selection.
