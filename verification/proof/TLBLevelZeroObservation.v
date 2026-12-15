From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic TLBLevelZeroBindings TLBLevelZeroSemantics
 X0ConnectionEquations OriginalX0Assertion LoInputKeys LoEvalInputs DUTAdd64SelectionTypes.
From firrtl Require Import LoFormalSnapshots.
Module TLBLevelZeroObservation.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma evaluation_zero_predicate choices phase previous sample resetting states old_state :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 firrtl.LoCircuit.LoCircuit.state_at [::] states = Some old_state ->
 Store.acc (8858%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = nseq 7 false ->
 Store.acc (8809%num) (firrtl.LoCircuit.LoCircuit.current_values old_state) = [::true].
Proof.
 move=> Run OldRoot Zero.
 have Valid : firrtl.LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact x0_top_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample (NSC.reg_ids lo_module_0_stmts)) as Transport.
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
 have Types id : List.In id NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.wires -> TE.vtyp id final_types = Fuint (NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.wire_width id).
 { move=> Member.
   have Initial := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.wire_types Member.
   have FullOutside := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.wire_frames Member.
   have Outside := DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.node_frame_pending id lo_module_0_stmts FullOutside.
   move/eqP: Initial => Initial.
   have Frame : TE.find id final_types = TE.find id (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
   have Converted := type_find_congruence id _ _ Frame.
   by rewrite Converted Initial. }
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state) sink body.
 { move=> Member. eapply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Typ : TE.vtyp (8858%num) final_types = Fuint 7.
 { apply Types. cbn [NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.wires List.In]; tauto. }
 have Pending : List.In lo_module_0_stmt_55251 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.pending. cbn [NutProof.TLBLevelZeroBindings.TLBLevelZeroBindings.statements List.In]; tauto. }
 exact (NutProof.TLBLevelZeroSemantics.TLBLevelZeroSemantics.predicate_zero choices phase [::] final_types (firrtl.LoCircuit.LoCircuit.current_values state)
   Typ Zero (Nodes _ _ Pending)).
Qed.
End TLBLevelZeroObservation.
