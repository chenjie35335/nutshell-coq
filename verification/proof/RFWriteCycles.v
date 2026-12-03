From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit
 LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs RFBindings
 RFContracts RFWriteCone RFEnabledWriteCone RFHoldCycles LoRFRegisterFacts TLBRegisterProjection
 X0ConnectionEquations X0TypeEnvironment OriginalX0Assertion.
Module RFWriteCycles.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module X := X0ConnectionEquations.X0ConnectionEquations.
Module T := X0TypeEnvironment.X0TypeEnvironment.
Module E := LoRFRegisterFacts.LoRFRegisterFacts.
Module Q := RFWriteCone.RFWriteCone.
Module U := RFEnabledWriteCone.RFEnabledWriteCone.
Module H := RFHoldCycles.RFHoldCycles.
Import RFBindings.RFBindings.
Strategy -100 [nut_pending nut_initial_known rf1_id].
Lemma rf_destination_initial_type : TE.vtyp (8027%num) (C.type_env lo_module_0_ports lo_module_0_stmts) = Fuint 5.
Proof. vm_compute. reflexivity. Qed.
Lemma rf_destination_node_frame : all (X.type_node_outside (8027%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rf_destination_pending_frame : all (X.type_node_outside (8027%num)) (C.pending lo_module_0_stmts) = true.
Proof. unfold C.pending. apply T.all_filter_preserve. exact rf_destination_node_frame. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp LoFirrtl.type_of_fexpr.
Local Opaque N.targets_disjoint_known N.pending_targets List.In.
Theorem rf1_enabled_cycle_writes choices phase previous inputs states :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists state, C.state_at [::] states = Some state /\
 (is_zero (Store.acc (8144%num) (C.current_values state)) = true ->
  is_zero (Store.acc (8029%num) (C.current_values state)) = false ->
  Store.acc (8027%num) (C.current_values state) = from_nat 5 1 ->
  Store.acc rf1_id (C.next_registers state) = C.fit (Fuint 64) (Store.acc (8025%num) (C.current_values state))).
Proof.
 move=> Run.
 have [state [Root Snapshot]] := E.eval_module_edge_snapshot choices phase 1 [::lo_module_0]
 (0%num) [::] previous inputs states Run.
 destruct Snapshot as [ports [statements [initial_store [initial_regs [types [known [children
 [raw_regs [Lookup [Initialize [Settle [Drives Fit]]]]]]]]]]]].
 rewrite RFContracts.RFContracts.rf_top_lookup in Lookup.
 have Equal := Some_inj Lookup.
 have PortsEqual := f_equal (fun m:C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) Equal.
 have StmtsEqual := f_equal (fun m:C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) Equal.
 cbn in PortsEqual,StmtsEqual. subst ports statements.
 have Valid : C.valid_sample lo_module_0_ports inputs = true.
 { eapply successful_eval_valid_sample; [exact RFContracts.RFContracts.rf_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _ H.rf_ports_unique Valid nut_pending_targets_disjoint_initial_known.
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 N.final_node_equation choices phase [::] types (C.current_values state) sink body.
 { move=> Member. eapply N.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Cone : List.Forall (Q.node_equation choices phase [::] types (C.current_values state)) Q.rf1_write_cone.
 { apply List.Forall_forall. move=> st Member.
   cbn [Q.rf1_write_cone List.In] in Member.
   repeat destruct Member as [Eq|Member]; try contradiction; subst st;
   apply Nodes; apply H.rf_write_pending; cbn [Q.rf1_write_cone List.In]; tauto. }
 have TypeFrame : TE.find rf1_id types = TE.find rf1_id (C.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply X.x0_settle_type_frame; [exact Settle|exact H.rf_pending_no_node_writer]. }
 have RegisterType : TE.vtyp rf1_id types = Fuint 64.
 { have Converted := type_find_congruence _ _ _ TypeFrame. by rewrite Converted H.rf_type_initial. }
 have DestinationFrame : TE.find (8027%num) types = TE.find (8027%num) (C.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply X.x0_settle_type_frame; [exact Settle|exact rf_destination_pending_frame]. }
 have DestinationType : TE.vtyp (8027%num) types = Fuint 5.
 { have Converted := type_find_congruence _ _ _ DestinationFrame. by rewrite Converted rf_destination_initial_type. }
 rewrite {1}rf1_driver_split in Drives.
 have [word [Ready [Value Raw]]] := register_drives_connection_projection choices phase [::]
 rf1_driver_prefix rf1_driver_suffix (C.reg_ids lo_module_0_stmts) known
 (C.current_values state) types initial_regs raw_regs rf1_id rf1_driver_body
 rf1_register_member rf1_driver_no_later_write Drives.
 rewrite rf1_declaration_split in Fit.
 have Next := E.reset_and_fit_inactive_self choices phase [::]
 rf1_declaration_prefix rf1_declaration_suffix known (C.current_values state) types raw_regs
 (C.next_registers state) rf1_id 64 (8145%num)
 rf1_declaration_before_frame rf1_declaration_after_frame Fit.
 exists state. split; first exact Root.
 move=> ResetDisabled WriteEnabled Destination. rewrite Next Raw.
 exact (U.rf1_enabled_write_value choices phase [::] types (C.current_values state) word
 Cone RegisterType DestinationType Value ResetDisabled WriteEnabled Destination).
Qed.
Print Assumptions rf1_enabled_cycle_writes.
End RFWriteCycles.
