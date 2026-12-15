From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership ActualFlatEdgeView ReferenceInstructionInputTypes LoInputKeys.
Definition reference_instruction_input_connections : seq OX_C.stmt :=
 [::lo_module_0_stmt_54601;lo_module_0_stmt_55677;lo_module_0_stmt_55876].
Definition reference_instruction_input_connection_positions : seq nat := [::54601;55677;55876].
Lemma reference_instruction_input_connection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) reference_instruction_input_connection_positions = reference_instruction_input_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_instruction_input_connection_bounds : all (fun i => i < size lo_module_0_stmts) reference_instruction_input_connection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_instruction_input_connection_filter : all x0_pending_filter reference_instruction_input_connections = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma reference_instruction_input_connection_member st : List.In st reference_instruction_input_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- reference_instruction_input_connection_slice. apply selected_nth_member. intros i Member.
 exact (OX_N.all_list_member _ _ _ _ reference_instruction_input_connection_bounds Member).
Qed.
Lemma reference_instruction_input_connection_pending st : List.In st reference_instruction_input_connections -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold OX_C.pending. apply List.filter_In. split; first exact (reference_instruction_input_connection_member _ Member).
 exact (OX_N.all_list_member _ _ _ _ reference_instruction_input_connection_filter Member).
Qed.
Print Assumptions reference_instruction_input_connection_pending.


Theorem reference_instruction_from_commit_register choices phase previous sample states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (8387%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = from_nat 64 3211443 ->
 Store.acc (9773%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = from_nat 32 3211443.
Proof.
 move=> Commit.
 have Types identifier : List.In (identifier,Fuint 32) reference_instruction_input_runtime_wires ->
 TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32.
 { move=> Member.
   have Initial := OX_N.all_list_member _ _ _ _ reference_instruction_input_runtime_initial_types Member.
   have Outside := OX_N.all_list_member _ _ _ _ reference_instruction_input_runtime_outside_pending Member.
   cbn [OX_T.wire_initial_check] in Initial. move/eqP: Initial => Initial.
   have Frame : TE.find identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = TE.find identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply OX_X.x0_settle_type_frame; [exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact Outside]. }
   have Converted := type_find_congruence identifier _ _ Frame.
   by rewrite Converted Initial. }
 have T8602 : TE.vtyp (8602%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32.
 { apply Types. unfold reference_instruction_input_runtime_wires; repeat (first [left; reflexivity|right]). }
 have P8602 : List.In lo_module_0_stmt_55876 (OX_C.pending lo_module_0_stmts).
 { apply reference_instruction_input_connection_pending. unfold reference_instruction_input_connections; repeat (first [left; reflexivity|right]). }
 have [word8602 [E8602 V8602]] := @NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections choices phase previous sample states view (8602%num) (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (8387%num))) P8602.
 change (Some (extract 31 0 (Store.acc (8387%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))) = Some word8602) in E8602.
 have Equal8602 := Some_inj E8602. subst word8602.
 rewrite T8602 Commit in V8602.
 change (Store.acc (8602%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = from_nat 32 3211443) in V8602.
 have T8901 : TE.vtyp (8901%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32.
 { apply Types. unfold reference_instruction_input_runtime_wires; repeat (first [left; reflexivity|right]). }
 have P8901 : List.In lo_module_0_stmt_55677 (OX_C.pending lo_module_0_stmts).
 { apply reference_instruction_input_connection_pending. unfold reference_instruction_input_connections; repeat (first [left; reflexivity|right]). }
 have [word8901 [E8901 V8901]] := @NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections choices phase previous sample states view (8901%num) (@Eref VarOrder.T (8602%num)) P8901.
 change (Some (Store.acc (8602%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = Some word8901) in E8901.
 have Equal8901 := Some_inj E8901. subst word8901.
 rewrite T8901 V8602 in V8901.
 change (Store.acc (8901%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = from_nat 32 3211443) in V8901.
 have T9773 : TE.vtyp (9773%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32.
 { apply Types. unfold reference_instruction_input_runtime_wires; repeat (first [left; reflexivity|right]). }
 have P9773 : List.In lo_module_0_stmt_54601 (OX_C.pending lo_module_0_stmts).
 { apply reference_instruction_input_connection_pending. unfold reference_instruction_input_connections; repeat (first [left; reflexivity|right]). }
 have [word9773 [E9773 V9773]] := @NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections choices phase previous sample states view (9773%num) (@Eref VarOrder.T (8901%num)) P9773.
 change (Some (Store.acc (8901%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = Some word9773) in E9773.
 have Equal9773 := Some_inj E9773. subst word9773.
 rewrite T9773 V8901 in V9773.
 change (Store.acc (9773%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = from_nat 32 3211443) in V9773.
 exact V9773.
Qed.
Print Assumptions reference_instruction_from_commit_register.
