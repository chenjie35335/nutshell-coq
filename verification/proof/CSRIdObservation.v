From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic CSRIdConeBindings CSRIdSemantics
 X0ConnectionEquations OriginalX0Assertion LoInputKeys LoEvalInputs DUTAdd64SelectionTypes.
From firrtl Require Import LoFormalSnapshots.
Module CSRIdObservation.







Strategy -100 [nut_pending nut_initial_known].
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp LoFirrtl.type_of_fexpr.
Lemma mhartid_evaluation_zero_predicate choices phase previous sample resetting states old_state :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 firrtl.LoCircuit.LoCircuit.state_at [::] states = Some old_state ->
 Store.acc (41903%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 ->
 Store.acc (41904%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 ->
 Store.acc (9689%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 ->
 Store.acc (8696%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = [::true].
Proof.
 move=> Run OldRoot Z41903 Z41904 Z9689.
 have Valid : firrtl.LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact x0_top_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample (firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)) as Transport.
 specialize (Transport x0_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known).
 rename Transport into Disjoint.
 have [state [Root Snapshot]] := firrtl.LoFormalSnapshots.LoFormalSnapshots.eval_module_settlement_snapshot choices phase 1
 [::lo_module_0] (0%num) [::] previous sample resetting states Run.
 destruct Snapshot as [actual_ports [actual_statements [initial_store [initial_regs
 [final_types [final_known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite x0_top_lookup in Actual.
 have ModuleEqual := Some_inj Actual.
 have PortsEqual := f_equal (fun m : firrtl.LoCircuit.LoCircuit.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) ModuleEqual.
 have StatementsEqual := f_equal (fun m : firrtl.LoCircuit.LoCircuit.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) ModuleEqual.
 cbn in PortsEqual,StatementsEqual. subst actual_ports actual_statements.
 rewrite Root in OldRoot. have Equal := Some_inj OldRoot. subst old_state.
 have Types id : List.In id NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wires -> TE.vtyp id final_types = Fuint 64.
 { move=> Member.
   have Initial := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wire_types Member.
   have FullOutside := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wire_frames Member.
   have Outside := DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.node_frame_pending id lo_module_0_stmts FullOutside.
   move/eqP: Initial => Initial.
   have Frame : TE.find id final_types = TE.find id (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
   have Converted := type_find_congruence id _ _ Frame.
   by rewrite Converted Initial. }
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) sink body.
 { move=> Member. eapply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Connections sink body : List.In (@Sfcnct VarOrder.T sink body) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) sink body.
 { move=> Member. eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.successful_settle_connection_equations; eassumption || exact nut_pending_targets_nodup. }
 have Pending st : List.In st NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { exact (NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_pending st). }
 have T7752 : TE.vtyp (7752%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wires List.In]; tauto. }
 have T8249 : TE.vtyp (8249%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wires List.In]; tauto. }
 have T8527 : TE.vtyp (8527%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wires List.In]; tauto. }
 have T9005 : TE.vtyp (9005%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wires List.In]; tauto. }
 have T9689 : TE.vtyp (9689%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wires List.In]; tauto. }
 have T9690 : TE.vtyp (9690%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wires List.In]; tauto. }
 have T9840 : TE.vtyp (9840%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wires List.In]; tauto. }
 have T41656 : TE.vtyp (41656%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wires List.In]; tauto. }
 have T41903 : TE.vtyp (41903%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wires List.In]; tauto. }
 have T41904 : TE.vtyp (41904%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_wires List.In]; tauto. }
 have M21352 : List.In lo_module_0_stmt_21352 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have [T42027 Z42027] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (42027%num) (41904%num)
 (Nodes _ _ M21352) T41904 Z41904.
 have M21415 : List.In lo_module_0_stmt_21415 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have Z41656 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (41656%num) (42027%num)
 (Connections _ _ M21415) T41656 Z42027.
 have M21861 : List.In lo_module_0_stmt_21861 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have Z8249 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8249%num) (41656%num)
 (Connections _ _ M21861) T8249 Z41656.
 have M56244 : List.In lo_module_0_stmt_56244 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have [T7751 Z7751] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (7751%num) (8249%num)
 (Nodes _ _ M56244) T8249 Z8249.
 have M56683 : List.In lo_module_0_stmt_56683 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have Z7752 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (7752%num) (7751%num)
 (Connections _ _ M56683) T7752 Z7751.
 have M55826 : List.In lo_module_0_stmt_55826 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have [T8526 Z8526] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8526%num) (7752%num)
 (Nodes _ _ M55826) T7752 Z7752.
 have M55915 : List.In lo_module_0_stmt_55915 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have Z8527 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8527%num) (8526%num)
 (Connections _ _ M55915) T8527 Z8526.
 have M54647 : List.In lo_module_0_stmt_54647 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have Z9690 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9690%num) (9689%num)
 (Connections _ _ M54647) T9690 Z9689.
 have M44283 : List.In lo_module_0_stmt_44283 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have [T14576 Z14576] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (14576%num) (9690%num)
 (Nodes _ _ M44283) T9690 Z9690.
 have M51754 : List.In lo_module_0_stmt_51754 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have [T10201 Z10201] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (10201%num) (14576%num)
 (Nodes _ _ M51754) T14576 Z14576.
 have M54064 : List.In lo_module_0_stmt_54064 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have Z9840 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9840%num) (10201%num)
 (Connections _ _ M54064) T9840 Z10201.
 have M54491 : List.In lo_module_0_stmt_54491 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have Z9005 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9005%num) (9840%num)
 (Connections _ _ M54491) T9005 Z9840.
 have M54255 : List.In lo_module_0_stmt_54255 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have M54256 : List.In lo_module_0_stmt_54256 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have M55534 : List.In lo_module_0_stmt_55534 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mhartid_statements List.In]; tauto. }
 have [T10144 Z10144] := NutProof.CSRIdSemantics.CSRIdSemantics.literal_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (10144%num) (Nodes _ _ M54255).
 have [T9841 Z9841] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9841%num) (10144%num) (Nodes _ _ M54256) T10144 Z10144.
 have Predicate := NutProof.CSRIdSemantics.CSRIdSemantics.equality_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8696%num) (8527%num) (9005%num) (Nodes _ _ M55534) T8527 T9005 Z8527 Z9005.
 exact Predicate.
Qed.
Lemma mimpid_evaluation_zero_predicate choices phase previous sample resetting states old_state :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 firrtl.LoCircuit.LoCircuit.state_at [::] states = Some old_state ->
 Store.acc (41905%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 ->
 Store.acc (41906%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 ->
 Store.acc (9691%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 ->
 Store.acc (8698%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = [::true].
Proof.
 move=> Run OldRoot Z41905 Z41906 Z9691.
 have Valid : firrtl.LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact x0_top_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample (firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)) as Transport.
 specialize (Transport x0_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known).
 rename Transport into Disjoint.
 have [state [Root Snapshot]] := firrtl.LoFormalSnapshots.LoFormalSnapshots.eval_module_settlement_snapshot choices phase 1
 [::lo_module_0] (0%num) [::] previous sample resetting states Run.
 destruct Snapshot as [actual_ports [actual_statements [initial_store [initial_regs
 [final_types [final_known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite x0_top_lookup in Actual.
 have ModuleEqual := Some_inj Actual.
 have PortsEqual := f_equal (fun m : firrtl.LoCircuit.LoCircuit.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) ModuleEqual.
 have StatementsEqual := f_equal (fun m : firrtl.LoCircuit.LoCircuit.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) ModuleEqual.
 cbn in PortsEqual,StatementsEqual. subst actual_ports actual_statements.
 rewrite Root in OldRoot. have Equal := Some_inj OldRoot. subst old_state.
 have Types id : List.In id NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wires -> TE.vtyp id final_types = Fuint 64.
 { move=> Member.
   have Initial := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wire_types Member.
   have FullOutside := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wire_frames Member.
   have Outside := DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.node_frame_pending id lo_module_0_stmts FullOutside.
   move/eqP: Initial => Initial.
   have Frame : TE.find id final_types = TE.find id (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
   have Converted := type_find_congruence id _ _ Frame.
   by rewrite Converted Initial. }
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) sink body.
 { move=> Member. eapply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Connections sink body : List.In (@Sfcnct VarOrder.T sink body) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) sink body.
 { move=> Member. eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.successful_settle_connection_equations; eassumption || exact nut_pending_targets_nodup. }
 have Pending st : List.In st NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { exact (NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_pending st). }
 have T7754 : TE.vtyp (7754%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wires List.In]; tauto. }
 have T8250 : TE.vtyp (8250%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wires List.In]; tauto. }
 have T8529 : TE.vtyp (8529%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wires List.In]; tauto. }
 have T9008 : TE.vtyp (9008%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wires List.In]; tauto. }
 have T9691 : TE.vtyp (9691%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wires List.In]; tauto. }
 have T9692 : TE.vtyp (9692%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wires List.In]; tauto. }
 have T9842 : TE.vtyp (9842%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wires List.In]; tauto. }
 have T41657 : TE.vtyp (41657%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wires List.In]; tauto. }
 have T41905 : TE.vtyp (41905%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wires List.In]; tauto. }
 have T41906 : TE.vtyp (41906%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_wires List.In]; tauto. }
 have M21351 : List.In lo_module_0_stmt_21351 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have [T42028 Z42028] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (42028%num) (41906%num)
 (Nodes _ _ M21351) T41906 Z41906.
 have M21414 : List.In lo_module_0_stmt_21414 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have Z41657 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (41657%num) (42028%num)
 (Connections _ _ M21414) T41657 Z42028.
 have M21860 : List.In lo_module_0_stmt_21860 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have Z8250 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8250%num) (41657%num)
 (Connections _ _ M21860) T8250 Z41657.
 have M56243 : List.In lo_module_0_stmt_56243 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have [T7753 Z7753] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (7753%num) (8250%num)
 (Nodes _ _ M56243) T8250 Z8250.
 have M56682 : List.In lo_module_0_stmt_56682 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have Z7754 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (7754%num) (7753%num)
 (Connections _ _ M56682) T7754 Z7753.
 have M55825 : List.In lo_module_0_stmt_55825 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have [T8528 Z8528] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8528%num) (7754%num)
 (Nodes _ _ M55825) T7754 Z7754.
 have M55914 : List.In lo_module_0_stmt_55914 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have Z8529 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8529%num) (8528%num)
 (Connections _ _ M55914) T8529 Z8528.
 have M54646 : List.In lo_module_0_stmt_54646 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have Z9692 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9692%num) (9691%num)
 (Connections _ _ M54646) T9692 Z9691.
 have M44285 : List.In lo_module_0_stmt_44285 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have [T14577 Z14577] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (14577%num) (9692%num)
 (Nodes _ _ M44285) T9692 Z9692.
 have M51753 : List.In lo_module_0_stmt_51753 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have [T10202 Z10202] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (10202%num) (14577%num)
 (Nodes _ _ M51753) T14577 Z14577.
 have M54063 : List.In lo_module_0_stmt_54063 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have Z9842 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9842%num) (10202%num)
 (Connections _ _ M54063) T9842 Z10202.
 have M54490 : List.In lo_module_0_stmt_54490 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have Z9008 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9008%num) (9842%num)
 (Connections _ _ M54490) T9008 Z9842.
 have M54253 : List.In lo_module_0_stmt_54253 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have M54254 : List.In lo_module_0_stmt_54254 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have M55530 : List.In lo_module_0_stmt_55530 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mimpid_statements List.In]; tauto. }
 have [T10145 Z10145] := NutProof.CSRIdSemantics.CSRIdSemantics.literal_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (10145%num) (Nodes _ _ M54253).
 have [T9843 Z9843] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9843%num) (10145%num) (Nodes _ _ M54254) T10145 Z10145.
 have Predicate := NutProof.CSRIdSemantics.CSRIdSemantics.equality_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8698%num) (8529%num) (9008%num) (Nodes _ _ M55530) T8529 T9008 Z8529 Z9008.
 exact Predicate.
Qed.
Lemma marchid_evaluation_zero_predicate choices phase previous sample resetting states old_state :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 firrtl.LoCircuit.LoCircuit.state_at [::] states = Some old_state ->
 Store.acc (41907%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 ->
 Store.acc (41908%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 ->
 Store.acc (9693%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 ->
 Store.acc (8700%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = [::true].
Proof.
 move=> Run OldRoot Z41907 Z41908 Z9693.
 have Valid : firrtl.LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact x0_top_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample (firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)) as Transport.
 specialize (Transport x0_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known).
 rename Transport into Disjoint.
 have [state [Root Snapshot]] := firrtl.LoFormalSnapshots.LoFormalSnapshots.eval_module_settlement_snapshot choices phase 1
 [::lo_module_0] (0%num) [::] previous sample resetting states Run.
 destruct Snapshot as [actual_ports [actual_statements [initial_store [initial_regs
 [final_types [final_known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite x0_top_lookup in Actual.
 have ModuleEqual := Some_inj Actual.
 have PortsEqual := f_equal (fun m : firrtl.LoCircuit.LoCircuit.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) ModuleEqual.
 have StatementsEqual := f_equal (fun m : firrtl.LoCircuit.LoCircuit.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) ModuleEqual.
 cbn in PortsEqual,StatementsEqual. subst actual_ports actual_statements.
 rewrite Root in OldRoot. have Equal := Some_inj OldRoot. subst old_state.
 have Types id : List.In id NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wires -> TE.vtyp id final_types = Fuint 64.
 { move=> Member.
   have Initial := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wire_types Member.
   have FullOutside := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wire_frames Member.
   have Outside := DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.node_frame_pending id lo_module_0_stmts FullOutside.
   move/eqP: Initial => Initial.
   have Frame : TE.find id final_types = TE.find id (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
   have Converted := type_find_congruence id _ _ Frame.
   by rewrite Converted Initial. }
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) sink body.
 { move=> Member. eapply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Connections sink body : List.In (@Sfcnct VarOrder.T sink body) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) sink body.
 { move=> Member. eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.successful_settle_connection_equations; eassumption || exact nut_pending_targets_nodup. }
 have Pending st : List.In st NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { exact (NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_pending st). }
 have T7756 : TE.vtyp (7756%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wires List.In]; tauto. }
 have T8251 : TE.vtyp (8251%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wires List.In]; tauto. }
 have T8531 : TE.vtyp (8531%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wires List.In]; tauto. }
 have T9011 : TE.vtyp (9011%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wires List.In]; tauto. }
 have T9693 : TE.vtyp (9693%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wires List.In]; tauto. }
 have T9694 : TE.vtyp (9694%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wires List.In]; tauto. }
 have T9844 : TE.vtyp (9844%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wires List.In]; tauto. }
 have T41658 : TE.vtyp (41658%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wires List.In]; tauto. }
 have T41907 : TE.vtyp (41907%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wires List.In]; tauto. }
 have T41908 : TE.vtyp (41908%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_wires List.In]; tauto. }
 have M21350 : List.In lo_module_0_stmt_21350 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have [T42029 Z42029] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (42029%num) (41908%num)
 (Nodes _ _ M21350) T41908 Z41908.
 have M21413 : List.In lo_module_0_stmt_21413 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have Z41658 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (41658%num) (42029%num)
 (Connections _ _ M21413) T41658 Z42029.
 have M21859 : List.In lo_module_0_stmt_21859 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have Z8251 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8251%num) (41658%num)
 (Connections _ _ M21859) T8251 Z41658.
 have M56242 : List.In lo_module_0_stmt_56242 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have [T7755 Z7755] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (7755%num) (8251%num)
 (Nodes _ _ M56242) T8251 Z8251.
 have M56681 : List.In lo_module_0_stmt_56681 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have Z7756 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (7756%num) (7755%num)
 (Connections _ _ M56681) T7756 Z7755.
 have M55824 : List.In lo_module_0_stmt_55824 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have [T8530 Z8530] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8530%num) (7756%num)
 (Nodes _ _ M55824) T7756 Z7756.
 have M55913 : List.In lo_module_0_stmt_55913 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have Z8531 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8531%num) (8530%num)
 (Connections _ _ M55913) T8531 Z8530.
 have M54645 : List.In lo_module_0_stmt_54645 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have Z9694 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9694%num) (9693%num)
 (Connections _ _ M54645) T9694 Z9693.
 have M44287 : List.In lo_module_0_stmt_44287 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have [T14578 Z14578] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (14578%num) (9694%num)
 (Nodes _ _ M44287) T9694 Z9694.
 have M51752 : List.In lo_module_0_stmt_51752 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have [T10203 Z10203] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (10203%num) (14578%num)
 (Nodes _ _ M51752) T14578 Z14578.
 have M54062 : List.In lo_module_0_stmt_54062 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have Z9844 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9844%num) (10203%num)
 (Connections _ _ M54062) T9844 Z10203.
 have M54489 : List.In lo_module_0_stmt_54489 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have Z9011 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9011%num) (9844%num)
 (Connections _ _ M54489) T9011 Z9844.
 have M54251 : List.In lo_module_0_stmt_54251 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have M54252 : List.In lo_module_0_stmt_54252 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have M55526 : List.In lo_module_0_stmt_55526 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.marchid_statements List.In]; tauto. }
 have [T10146 Z10146] := NutProof.CSRIdSemantics.CSRIdSemantics.literal_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (10146%num) (Nodes _ _ M54251).
 have [T9845 Z9845] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9845%num) (10146%num) (Nodes _ _ M54252) T10146 Z10146.
 have Predicate := NutProof.CSRIdSemantics.CSRIdSemantics.equality_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8700%num) (8531%num) (9011%num) (Nodes _ _ M55526) T8531 T9011 Z8531 Z9011.
 exact Predicate.
Qed.
Lemma mvendorid_evaluation_zero_predicate choices phase previous sample resetting states old_state :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 firrtl.LoCircuit.LoCircuit.state_at [::] states = Some old_state ->
 Store.acc (41909%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 ->
 Store.acc (41910%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 ->
 Store.acc (9695%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 ->
 Store.acc (8702%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = [::true].
Proof.
 move=> Run OldRoot Z41909 Z41910 Z9695.
 have Valid : firrtl.LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact x0_top_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample (firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)) as Transport.
 specialize (Transport x0_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known).
 rename Transport into Disjoint.
 have [state [Root Snapshot]] := firrtl.LoFormalSnapshots.LoFormalSnapshots.eval_module_settlement_snapshot choices phase 1
 [::lo_module_0] (0%num) [::] previous sample resetting states Run.
 destruct Snapshot as [actual_ports [actual_statements [initial_store [initial_regs
 [final_types [final_known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite x0_top_lookup in Actual.
 have ModuleEqual := Some_inj Actual.
 have PortsEqual := f_equal (fun m : firrtl.LoCircuit.LoCircuit.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) ModuleEqual.
 have StatementsEqual := f_equal (fun m : firrtl.LoCircuit.LoCircuit.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) ModuleEqual.
 cbn in PortsEqual,StatementsEqual. subst actual_ports actual_statements.
 rewrite Root in OldRoot. have Equal := Some_inj OldRoot. subst old_state.
 have Types id : List.In id NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wires -> TE.vtyp id final_types = Fuint 64.
 { move=> Member.
   have Initial := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wire_types Member.
   have FullOutside := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wire_frames Member.
   have Outside := DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.node_frame_pending id lo_module_0_stmts FullOutside.
   move/eqP: Initial => Initial.
   have Frame : TE.find id final_types = TE.find id (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
   have Converted := type_find_congruence id _ _ Frame.
   by rewrite Converted Initial. }
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) sink body.
 { move=> Member. eapply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Connections sink body : List.In (@Sfcnct VarOrder.T sink body) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) sink body.
 { move=> Member. eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.successful_settle_connection_equations; eassumption || exact nut_pending_targets_nodup. }
 have Pending st : List.In st NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { exact (NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_pending st). }
 have T7758 : TE.vtyp (7758%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wires List.In]; tauto. }
 have T8252 : TE.vtyp (8252%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wires List.In]; tauto. }
 have T8533 : TE.vtyp (8533%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wires List.In]; tauto. }
 have T9014 : TE.vtyp (9014%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wires List.In]; tauto. }
 have T9695 : TE.vtyp (9695%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wires List.In]; tauto. }
 have T9696 : TE.vtyp (9696%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wires List.In]; tauto. }
 have T9846 : TE.vtyp (9846%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wires List.In]; tauto. }
 have T41659 : TE.vtyp (41659%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wires List.In]; tauto. }
 have T41909 : TE.vtyp (41909%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wires List.In]; tauto. }
 have T41910 : TE.vtyp (41910%num) final_types = Fuint 64.
 { apply Types. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_wires List.In]; tauto. }
 have M21349 : List.In lo_module_0_stmt_21349 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have [T42030 Z42030] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (42030%num) (41910%num)
 (Nodes _ _ M21349) T41910 Z41910.
 have M21412 : List.In lo_module_0_stmt_21412 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have Z41659 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (41659%num) (42030%num)
 (Connections _ _ M21412) T41659 Z42030.
 have M21858 : List.In lo_module_0_stmt_21858 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have Z8252 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8252%num) (41659%num)
 (Connections _ _ M21858) T8252 Z41659.
 have M56241 : List.In lo_module_0_stmt_56241 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have [T7757 Z7757] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (7757%num) (8252%num)
 (Nodes _ _ M56241) T8252 Z8252.
 have M56680 : List.In lo_module_0_stmt_56680 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have Z7758 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (7758%num) (7757%num)
 (Connections _ _ M56680) T7758 Z7757.
 have M55823 : List.In lo_module_0_stmt_55823 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have [T8532 Z8532] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8532%num) (7758%num)
 (Nodes _ _ M55823) T7758 Z7758.
 have M55912 : List.In lo_module_0_stmt_55912 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have Z8533 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8533%num) (8532%num)
 (Connections _ _ M55912) T8533 Z8532.
 have M54644 : List.In lo_module_0_stmt_54644 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have Z9696 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9696%num) (9695%num)
 (Connections _ _ M54644) T9696 Z9695.
 have M44289 : List.In lo_module_0_stmt_44289 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have [T14579 Z14579] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (14579%num) (9696%num)
 (Nodes _ _ M44289) T9696 Z9696.
 have M51751 : List.In lo_module_0_stmt_51751 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have [T10204 Z10204] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (10204%num) (14579%num)
 (Nodes _ _ M51751) T14579 Z14579.
 have M54061 : List.In lo_module_0_stmt_54061 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have Z9846 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9846%num) (10204%num)
 (Connections _ _ M54061) T9846 Z10204.
 have M54488 : List.In lo_module_0_stmt_54488 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have Z9014 := NutProof.CSRIdSemantics.CSRIdSemantics.alias_connection_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9014%num) (9846%num)
 (Connections _ _ M54488) T9014 Z9846.
 have M54249 : List.In lo_module_0_stmt_54249 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have M54250 : List.In lo_module_0_stmt_54250 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have M55522 : List.In lo_module_0_stmt_55522 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply Pending. cbn [NutProof.CSRIdConeBindings.CSRIdConeBindings.mvendorid_statements List.In]; tauto. }
 have [T10147 Z10147] := NutProof.CSRIdSemantics.CSRIdSemantics.literal_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (10147%num) (Nodes _ _ M54249).
 have [T9847 Z9847] := NutProof.CSRIdSemantics.CSRIdSemantics.alias_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (9847%num) (10147%num) (Nodes _ _ M54250) T10147 Z10147.
 have Predicate := NutProof.CSRIdSemantics.CSRIdSemantics.equality_node_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) (8702%num) (8533%num) (9014%num) (Nodes _ _ M55522) T8533 T9014 Z8533 Z9014.
 exact Predicate.
Qed.
End CSRIdObservation.
