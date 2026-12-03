From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr
 LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs LoRFRegisterFacts
 LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations X0TypeEnvironment
 OriginalX0Assertion OriginalALUAssertion RFWriteCone DUTAdd64Cone.
Module ALUWritebackPipelineContracts.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module E := LoRFRegisterFacts.LoRFRegisterFacts.
Module I := LoRFInitializationFacts.LoRFInitializationFacts.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module S := LoFormalExecutionFacts.LoFormalExecutionFacts.
Module X := X0ConnectionEquations.X0ConnectionEquations.
Module T := X0TypeEnvironment.X0TypeEnvironment.
Module Q := RFWriteCone.RFWriteCone.
Strategy -100 [nut_pending nut_initial_known].
Definition pipe_decl_prefix := take 56170 lo_module_0_stmts.
Definition pipe_decl_suffix := drop 56171 lo_module_0_stmts.
Definition pipe_drive_prefix := take 56837 lo_module_0_stmts.
Definition pipe_drive_suffix := drop 56838 lo_module_0_stmts.
Lemma pipe_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56170 =
 @Sreg VarOrder.T (E.inactive_self_register (7452%num) 64 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56837 =
 @Sfcnct VarOrder.T (7452%num) (@Eref VarOrder.T (7451%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_decl_bound : 56170 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_drive_bound : 56837 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_decl_split : lo_module_0_stmts = pipe_decl_prefix ++
 @Sreg VarOrder.T (E.inactive_self_register (7452%num) 64 (1298%num)) :: pipe_decl_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ pipe_decl_bound) pipe_decl_nth. reflexivity. Qed.
Lemma pipe_drive_split : lo_module_0_stmts = pipe_drive_prefix ++
 @Sfcnct VarOrder.T (7452%num) (@Eref VarOrder.T (7451%num)) :: pipe_drive_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ pipe_drive_bound) pipe_drive_nth. reflexivity. Qed.
Lemma pipe_no_earlier_decl : all (E.reg_outside (7452%num)) pipe_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_no_later_decl : all (E.reg_outside (7452%num)) pipe_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_no_later_drive : all (register_outside (7452%num)) pipe_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_is_register : (7452%num) \in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_initial_known : (7452%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition pipe_equation_positions := [::21817;56232].
Definition pipe_equation_statements : seq C.stmt := [::lo_module_0_stmt_21817;lo_module_0_stmt_56232].
Lemma pipe_equation_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) pipe_equation_positions = pipe_equation_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_equation_bounds : all (fun n => n < size lo_module_0_stmts) pipe_equation_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_equation_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in C.reg_ids lo_module_0_stmts)
 | _ => true end) pipe_equation_statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_equation_member st : List.In st pipe_equation_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -pipe_equation_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (N.all_list_member _ _ _ _ pipe_equation_bounds Member).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma pipe_equation_pending st : List.In st pipe_equation_statements -> List.In st (C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold C.pending. apply List.filter_In. split; first exact (pipe_equation_member _ Member).
 exact (N.all_list_member _ _ _ _ pipe_equation_filter Member).
Qed.
Definition pipe_frontier : seq (VarOrder.T*fgtyp) := [::(7452%num,Fuint 64);(8260%num,Fuint 64)].
Lemma pipe_initial_types : all (fun kv => TE.vtyp kv.1 (C.type_env lo_module_0_ports lo_module_0_stmts) == kv.2) pipe_frontier = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_node_frame : all (fun kv => all (X.type_node_outside kv.1) lo_module_0_stmts) pipe_frontier = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_pending_frame : all (S.outside_targets (7452%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7452%num) Member (N.mem_to_list_in _ _ pipe_initial_known)).
Qed.
Lemma pipe_type_pending identifier statements : all (X.type_node_outside identifier) statements ->
 all (X.type_node_outside identifier) (C.pending statements).
Proof. unfold C.pending. apply T.all_filter_preserve. Qed.
Lemma uint_fit_idempotent width word : C.fit (Fuint width) (C.fit (Fuint width) word) = C.fit (Fuint width) word.
Proof. rewrite !dut_fit_uint_low. apply low_low. exact (leqnn width). Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp LoFirrtl.type_of_fexpr.
Local Opaque N.targets_disjoint_known N.pending_targets List.In.
Theorem pipe_alu_enabled_edge choices phase previous inputs states :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists state, C.state_at [::] states = Some state /\
 (is_zero (Store.acc (8256%num) (C.current_values state)) = false ->
 Store.acc (7452%num) (C.next_registers state) = C.fit (Fuint 64) (Store.acc (41695%num) (C.current_values state))).
Proof.
 move=> Run.
 have [state [Root Snapshot]] := E.eval_module_edge_snapshot choices phase 1 [::lo_module_0]
 (0%num) [::] previous inputs states Run.
 destruct Snapshot as [ports [statements [initial_store [initial_regs [types [known [children
 [raw_regs [Lookup [Initialize [Settle [Drives Fit]]]]]]]]]]]].
 rewrite nutcore_top_lookup in Lookup.
 have Equal := Some_inj Lookup.
 have PortsEqual := f_equal (fun m:C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) Equal.
 have StmtsEqual := f_equal (fun m:C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) Equal.
 cbn in PortsEqual,StmtsEqual. subst ports statements.
 have Valid : C.valid_sample lo_module_0_ports inputs = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _ nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 N.final_node_equation choices phase [::] types (C.current_values state) sink body.
 { move=> Member. eapply N.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Connections sink body : List.In (@Sfcnct VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 X.final_connection_equation choices phase [::] types (C.current_values state) sink body.
 { move=> Member. eapply X.successful_settle_connection_equations; eassumption || exact nut_pending_targets_nodup. }
 have Frontier identifier typ : List.In (identifier,typ) pipe_frontier -> TE.vtyp identifier types = typ.
 { move=> Member.
   have Initial := N.all_list_member _ _ _ _ pipe_initial_types Member.
   have Full := N.all_list_member _ _ _ _ pipe_node_frame Member.
   cbn [fst snd] in Initial,Full. move/eqP: Initial => Initial.
   have Outside := pipe_type_pending identifier lo_module_0_stmts Full.
   have Frame : TE.find identifier types = TE.find identifier (C.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply X.x0_settle_type_frame; [exact Settle|exact Outside]. }
   have Typed := type_find_congruence _ _ _ Frame. by rewrite Typed Initial. }
 have RegisterType : TE.vtyp (7452%num) types = Fuint 64.
 { apply Frontier. cbn [pipe_frontier List.In]. by left. }
 have SourceType : TE.vtyp (8260%num) types = Fuint 64.
 { apply Frontier. cbn [pipe_frontier List.In]. right. by left. }
 have SourceEquation := Connections (8260%num) (@Eref VarOrder.T (41695%num)).
 have SourceMember : List.In (@Sfcnct VarOrder.T (8260%num) (@Eref VarOrder.T (41695%num))) (C.pending lo_module_0_stmts).
 { apply pipe_equation_pending. cbn [pipe_equation_statements List.In]. by left. }
 specialize (SourceEquation SourceMember).
 destruct SourceEquation as [source_word [SourceValue SourceSink]].
 change (Some (Store.acc (41695%num) (C.current_values state)) = Some source_word) in SourceValue.
 inversion SourceValue; subst source_word. rewrite SourceType in SourceSink.
 have NodeEquation := Nodes (7451%num) (@Emux VarOrder.T (@Eref VarOrder.T (8256%num))
 (@Eref VarOrder.T (8260%num)) (@Eref VarOrder.T (7452%num))).
 have NodeMember : List.In (@Snode VarOrder.T (7451%num) (@Emux VarOrder.T (@Eref VarOrder.T (8256%num))
 (@Eref VarOrder.T (8260%num)) (@Eref VarOrder.T (7452%num)))) (C.pending lo_module_0_stmts).
 { apply pipe_equation_pending. cbn [pipe_equation_statements List.In]. right. by left. }
 specialize (NodeEquation NodeMember).
 have [NodeType NodeSink] := Q.node_legacy choices phase [::] types (C.current_values state) _ _ NodeEquation Logic.eq_refl.
 rewrite {1}pipe_drive_split in Drives.
 have [word [Ready [DriverValue Raw]]] := register_drives_connection_projection choices phase [::]
 pipe_drive_prefix pipe_drive_suffix (C.reg_ids lo_module_0_stmts) known
 (C.current_values state) types initial_regs raw_regs (7452%num) (@Eref VarOrder.T (7451%num))
 pipe_is_register pipe_no_later_drive Drives.
 change (Some (Store.acc (7451%num) (C.current_values state)) = Some word) in DriverValue.
 have WordValue := Some_inj DriverValue. rewrite -WordValue in Raw.
 rewrite pipe_decl_split in Fit.
 have Next := E.reset_and_fit_inactive_self choices phase [::] pipe_decl_prefix pipe_decl_suffix known
 (C.current_values state) types raw_regs (C.next_registers state) (7452%num) 64 (1298%num)
 pipe_no_earlier_decl pipe_no_later_decl Fit.
 exists state. split; first exact Root.
 move=> Enable. rewrite Q.value_mux in NodeSink. cbn [LoFirrtl.type_of_fexpr] in NodeSink.
 rewrite SourceType RegisterType !Q.value_ref Enable in NodeSink.
 change (Store.acc (7451%num) (C.current_values state) = C.fit (Fuint 64)
 (zext 0 (Store.acc (8260%num) (C.current_values state)))) in NodeSink.
 rewrite zext0 SourceSink uint_fit_idempotent in NodeSink.
 by rewrite Next Raw NodeSink uint_fit_idempotent.
Qed.
Theorem pipe_current_from_previous_edge choices phase previous inputs states old_state :
 C.state_at [::] previous = Some old_state ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (7452%num) (C.current_values state) = Store.acc (7452%num) (C.next_registers old_state).
Proof.
 move=> Previous Run.
 have [state [Root Snapshot]] := E.eval_module_edge_snapshot choices phase 1 [::lo_module_0]
 (0%num) [::] previous inputs states Run.
 destruct Snapshot as [ports [statements [initial_store [initial_regs [types [known [children
 [raw_regs [Lookup [Initialize [Settle [Drives Fit]]]]]]]]]]]].
 rewrite nutcore_top_lookup in Lookup. have Equal := Some_inj Lookup.
 have PortsEqual := f_equal (fun m:C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) Equal.
 have StmtsEqual := f_equal (fun m:C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) Equal.
 cbn in PortsEqual,StmtsEqual. subst ports statements.
 rewrite Previous pipe_decl_split in Initialize.
 have [Initialized _] := I.initialize_inactive_self_held choices phase [::] pipe_decl_prefix pipe_decl_suffix old_state
 _ _ _ initial_store initial_regs (7452%num) 64 (1298%num) pipe_no_later_decl Initialize.
 have Frame : Store.acc (7452%num) (C.current_values state) = Store.acc (7452%num) initial_store.
 { eapply S.settle_store_frame; [exact Settle|exact pipe_pending_frame]. }
 exists state. split; first exact Root. by rewrite Frame Initialized.
Qed.
Theorem pipe_two_real_cycles choices first_phase phase older first_inputs previous inputs states :
 R.eval_module choices first_phase 1 [::lo_module_0] (0%num) [::] older first_inputs false = Some previous ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists before after, C.state_at [::] previous = Some before /\ C.state_at [::] states = Some after /\
 (is_zero (Store.acc (8256%num) (C.current_values before)) = false ->
 Store.acc (7452%num) (C.current_values after) = C.fit (Fuint 64) (Store.acc (41695%num) (C.current_values before))).
Proof.
 move=> BeforeRun AfterRun.
 have [before [BeforeRoot Advance]] := pipe_alu_enabled_edge choices first_phase older first_inputs previous BeforeRun.
 have [after [AfterRoot Carry]] := pipe_current_from_previous_edge choices phase previous inputs states before BeforeRoot AfterRun.
 exists before,after. split; first exact BeforeRoot. split; first exact AfterRoot.
 move=> Enable. rewrite Carry. exact (Advance Enable).
Qed.
Print Assumptions pipe_alu_enabled_edge.
Print Assumptions pipe_current_from_previous_edge.
Print Assumptions pipe_two_real_cycles.
End ALUWritebackPipelineContracts.
