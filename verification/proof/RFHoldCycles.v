From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit
 LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs
 RFBindings RFContracts RFStateContracts RFWriteCone LoRFRegisterFacts TLBRegisterProjection
 X0ConnectionEquations X0TypeEnvironment OriginalX0Assertion OriginalALUAssertion.
Module RFHoldCycles.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module X := X0ConnectionEquations.X0ConnectionEquations.
Module T := X0TypeEnvironment.X0TypeEnvironment.
Module E := LoRFRegisterFacts.LoRFRegisterFacts.
Module Q := RFWriteCone.RFWriteCone.
Import RFBindings.RFBindings.
Strategy -100 [nut_pending nut_initial_known rf1_id].
Lemma rf_ports_unique : uniq (map C.port_id lo_module_0_ports) = true.
Proof. vm_compute. reflexivity. Qed.
Definition rf_write_positions := [::16402;16403;16405;16437;16513].
Lemma rf_write_actual_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) rf_write_positions = Q.rf1_write_cone.
Proof. vm_compute. reflexivity. Qed.
Lemma rf_write_positions_bounded : all (fun n => n < size lo_module_0_stmts) rf_write_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rf_write_member st : List.In st Q.rf1_write_cone -> List.In st lo_module_0_stmts.
Proof.
 rewrite -rf_write_actual_slice. move=> Member. apply List.in_map_iff in Member. destruct Member as [index [Equal Member]]. subst st.
 apply nth_list_member. exact (N.all_list_member _ _ _ _ rf_write_positions_bounded Member).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids.
Lemma rf_write_pending sink body : List.In (@Snode VarOrder.T sink body) Q.rf1_write_cone ->
 List.In (@Snode VarOrder.T sink body) (C.pending lo_module_0_stmts).
Proof.
 move=> Member. apply snode_is_pending. exact (rf_write_member _ Member).
Qed.
Lemma rf_type_initial : TE.vtyp rf1_id (C.type_env lo_module_0_ports lo_module_0_stmts) = Fuint 64.
Proof. vm_compute. reflexivity. Qed.
Lemma rf_no_node_writer : all (X.type_node_outside rf1_id) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Transparent C.pending.
Lemma rf_pending_no_node_writer : all (X.type_node_outside rf1_id) (C.pending lo_module_0_stmts) = true.
Proof. unfold C.pending. apply T.all_filter_preserve. exact rf_no_node_writer. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp LoFirrtl.type_of_fexpr.
Local Opaque N.targets_disjoint_known N.pending_targets List.In.
Theorem rf1_disabled_cycle_holds choices phase previous inputs states old_state :
 C.state_at [::] previous = Some old_state ->
 size (Store.acc rf1_id (C.next_registers old_state)) = 64 ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists state, C.state_at [::] states = Some state /\
 (is_zero (Store.acc (8144%num) (C.current_values state)) = true ->
  is_zero (Store.acc (8029%num) (C.current_values state)) = true ->
  Store.acc rf1_id (C.next_registers state) = Store.acc rf1_id (C.current_values state)).
Proof.
 move=> Previous PreviousWidth Run.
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
 have Disjoint := targets_disjoint_valid_sample _ _ _ _ rf_ports_unique Valid nut_pending_targets_disjoint_initial_known.
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 N.final_node_equation choices phase [::] types (C.current_values state) sink body.
 { move=> Member. eapply N.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Cone : List.Forall (Q.node_equation choices phase [::] types (C.current_values state)) Q.rf1_write_cone.
 { apply List.Forall_forall. move=> st Member.
   have Actual := rf_write_member _ Member.
   cbn [Q.rf1_write_cone List.In] in Member.
   repeat destruct Member as [Eq|Member]; try contradiction; subst st;
   apply Nodes; apply rf_write_pending; cbn [Q.rf1_write_cone List.In]; tauto. }
 have TypeFrame : TE.find rf1_id types = TE.find rf1_id (C.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply X.x0_settle_type_frame; [exact Settle|exact rf_pending_no_node_writer]. }
 have RegisterType : TE.vtyp rf1_id types = Fuint 64.
 { have Converted := type_find_congruence _ _ _ TypeFrame. by rewrite Converted rf_type_initial. }
 have [same [SameRoot Current]] := RFStateContracts.RFStateContracts.rf1_current_from_previous_edge choices phase previous inputs states old_state Previous Run.
 rewrite Root in SameRoot. have Same := Some_inj SameRoot. subst same.
 have RegisterWidth : size (Store.acc rf1_id (C.current_values state)) = 64 by rewrite Current PreviousWidth.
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
 move=> ResetDisabled WriteDisabled. rewrite Next Raw.
 exact (Q.rf1_disabled_write_holds choices phase [::] types (C.current_values state) word
 Cone RegisterType RegisterWidth Value ResetDisabled WriteDisabled).
Qed.
Print Assumptions rf1_disabled_cycle_holds.
End RFHoldCycles.
