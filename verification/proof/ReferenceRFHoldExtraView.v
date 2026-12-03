From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ValueFlowCertificates ReferenceRFHoldExtraValues ReferenceAddRDView
 ActualFlatEdgeView ReferenceDecodeViewTypes ReferenceDecodeFrontier DUTAdd64Membership OriginalALUAssertion.
Definition reference_hold_extra_positions : seq nat := [::23951;23952;23953;23954;23955;23956;23957;25125;25126;25128;25129;24238;24239;24242;24243;24246;24247;24250;24251;24254;24255;24258;24259;24262;24263;24266;24267;24270;24271].
Lemma reference_hold_extra_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts)
 reference_hold_extra_positions = reference_hold_extra_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_hold_extra_bounds : all (fun index => index < size lo_module_0_stmts) reference_hold_extra_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_hold_extra_member statement : List.In statement reference_hold_extra_nodes -> List.In statement lo_module_0_stmts.
Proof.
 rewrite -reference_hold_extra_slice. apply selected_nth_member. move=> index Member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ reference_hold_extra_bounds Member).
Qed.
Lemma reference_hold_extra_all_nodes : all reference_rd_is_node reference_hold_extra_nodes = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids.
Theorem reference_hold_extra_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) identifier :
 Store.acc (14936%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = from_nat 32 3211443 ->
 Store.acc (9772%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true] ->
 List.In identifier [::(26351%num);(33911%num);(33982%num);(34051%num);(34128%num);(34203%num);(34278%num);(34352%num);(34426%num);(34500%num);(34575%num);(34651%num)] ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc identifier (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false].
Proof.
 move=> Instruction Valid Member.
 apply (reference_hold_extra_values choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) identifier).
 - exact (reference_decode_view_instruction_type choices phase previous sample states view).
 - apply (reference_decode_view_wire_types choices phase previous sample states view).
   unfold reference_decode_runtime_wires. right. by left.
 - exact Instruction.
 - exact Valid.
 - apply List.Forall_forall. move=> statement RowMember.
   have NodeShape := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ reference_hold_extra_all_nodes RowMember.
   destruct statement as [|id typ|reg|mem|inst|sink body|sink body|sink|cond yes no|clk en ret]; try discriminate NodeShape.
   change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
   (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body).
   apply (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink body).
   apply snode_is_pending. exact (reference_hold_extra_member _ RowMember).
 - exact Member.
Qed.
Print Assumptions reference_hold_extra_in_view.
