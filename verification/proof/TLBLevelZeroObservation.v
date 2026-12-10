From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic TLBLevelZeroBindings TLBLevelZeroSemantics
 X0ConnectionEquations OriginalX0Assertion LoInputKeys LoEvalInputs DUTAdd64SelectionTypes.
From firrtl Require Import LoFormalSnapshots.
Module TLBLevelZeroObservation.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module S := LoFormalSnapshots.LoFormalSnapshots.
Module X := X0ConnectionEquations.X0ConnectionEquations.
Module B := TLBLevelZeroBindings.TLBLevelZeroBindings.
Module Z := TLBLevelZeroSemantics.TLBLevelZeroSemantics.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma evaluation_zero_predicate choices phase previous sample resetting states old_state :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 C.state_at [::] states = Some old_state ->
 Store.acc (8858%num) (C.current_values old_state) = nseq 7 false ->
 Store.acc (8809%num) (C.current_values old_state) = [::true].
Proof.
 move=> Run OldRoot Zero.
 have Valid : C.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact x0_top_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample (NSC.reg_ids lo_module_0_stmts)) as Transport.
 specialize (Transport x0_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known).
 rename Transport into Disjoint.
 have [state [Root Snapshot]] := S.eval_module_settlement_snapshot choices phase 1
 [::lo_module_0] (0%num) [::] previous sample resetting states Run.
 destruct Snapshot as [actual_ports [actual_statements [initial_store [initial_regs
 [final_types [final_known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite x0_top_lookup in Actual.
 have ModuleEqual := Some_inj Actual.
 have PortsEqual := f_equal (fun m : C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) ModuleEqual.
 have StatementsEqual := f_equal (fun m : C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) ModuleEqual.
 cbn in PortsEqual,StatementsEqual. subst actual_ports actual_statements.
 rewrite Root in OldRoot. have Equal := Some_inj OldRoot. subst old_state.
 have Types id : List.In id B.wires -> TE.vtyp id final_types = Fuint (B.wire_width id).
 { move=> Member.
   have Initial := N.all_list_member _ _ _ _ B.wire_types Member.
   have FullOutside := N.all_list_member _ _ _ _ B.wire_frames Member.
   have Outside := DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.node_frame_pending id lo_module_0_stmts FullOutside.
   move/eqP: Initial => Initial.
   have Frame : TE.find id final_types = TE.find id (C.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply X.x0_settle_type_frame; [exact Settle|exact Outside]. }
   have Converted := type_find_congruence id _ _ Frame.
   by rewrite Converted Initial. }
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 N.final_node_equation choices phase [::] final_types (C.current_values state) sink body.
 { move=> Member. eapply N.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Typ : TE.vtyp (8858%num) final_types = Fuint 7.
 { apply Types. cbn [B.wires List.In]; tauto. }
 have Pending : List.In lo_module_0_stmt_55251 (C.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 exact (Z.predicate_zero choices phase [::] final_types (C.current_values state)
   Typ Zero (Nodes _ _ Pending)).
Qed.
End TLBLevelZeroObservation.
