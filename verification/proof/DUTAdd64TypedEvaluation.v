From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs
 OriginalX0Assertion OriginalALUAssertion DUTAdd64Cone DUTAdd64Membership DUTAdd64Evaluation DUTAdd64Types DUTAdd64Connections.
Strategy -100 [nut_initial_known nut_pending].
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids TE.vtyp.
Theorem add64_evaluation_typed_equations choices phase previous sample resetting states :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 exists state types, OX_C.state_at [::] states = Some state /\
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
 exists state,final_types. split; first exact Root.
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
Print Assumptions add64_evaluation_typed_equations.
