From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone ActualFlatEdgeView ActualRegisterLane
 LoSelectedPath LoSelectedPathFacts ReferenceAddPathEdgeTypes TypeFlowCertificates
 DUTISUOperandTypes DUTISUOperandView DUTISUOperandFrontier DUTRFSharedMetadata
 DUTQueueOperandIssueWire OperandZeroGateNode ALUWritebackPipelineContracts RFReadComparison.
Module DUTRFIndexedReadCore.
Definition indices : seq nat := iota 1 31.
Definition bank_register index : VarOrder.T := N.of_nat (45966 - 3*index).
Definition read_index right : VarOrder.T := if right then (8098%num) else (8099%num).
Definition read_output right : VarOrder.T := if right then (46094%num) else (46145%num).
Definition mux_identifier right index : VarOrder.T :=
 N.of_nat ((if right then 46127 else 46178) - index).
Definition literal_width index :=
 if index < 2 then 1 else if index < 4 then 2 else
 if index < 8 then 3 else if index < 16 then 4 else 5.
Definition read_parameters right index : ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.lane_parameters := {|
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_extract := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_data_alias := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_select := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_gate := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_zero := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination := read_index right;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index := index;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width := literal_width index;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal := from_nat (literal_width index) index |}.
Definition mux_edge right selected index :=
 MuxNode (mux_identifier right index)
 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.comparison (read_parameters right index))
 (bank_register index) (mux_identifier right index.-1) (index == selected).
Definition read_edges right index :=
 RefNode (read_output right) (mux_identifier right 31) ::
 take (32-index) (map (mux_edge right index) (rev indices)).
Definition full_positions right : seq nat := if right then [::131;130;129;128;127;126;125;124;123;122;121;120;119;118;117;116;115;114;113;112;111;110;109;108;107;106;105;104;103;102;101;100] else [::67;66;65;64;63;62;61;60;59;58;57;56;55;54;53;52;51;50;49;48;47;46;45;44;43;42;41;40;39;38;37;36].
Definition read_positions right index := take (33-index) (full_positions right).
Ltac finite_index Index idx :=
 cbn [indices iota List.In] in Index;
 repeat destruct Index as [Equal|Index]; try contradiction; subst idx.

(* The formula is checked against the exact existing operand-cone AST on
   both ports for every physical nonzero bank, including x1. *)
Lemma read_ast right index : List.In index indices ->
 map edge_statement (read_edges right index) =
 map (nth (@Sskip VarOrder.T) dut_isu_operand_type_nodes) (read_positions right index).
Proof. intro Index. destruct right; finite_index Index index; vm_compute; reflexivity. Qed.
Lemma positions_bounded right index : List.In index indices ->
 all (fun n => n < size dut_isu_operand_type_nodes) (read_positions right index) = true.
Proof. intro Index. destruct right; finite_index Index index; vm_compute; reflexivity. Qed.
Lemma read_connected right index : List.In index indices ->
 path_connected (read_output right) (bank_register index) (read_edges right index).
Proof. intro Index. destruct right; finite_index Index index; vm_compute; repeat split; reflexivity. Qed.

Definition all_edges := flatten (map (fun index => read_edges false index ++ read_edges true index) indices).
Definition type_targets := flatten (map selected_edge_type_identifiers all_edges).
Lemma read_type_certificate :
 check_type_targets type_targets (Fuint 64)
 (propagate_node_types dut_isu_operand_type_nodes (frontier_type_table dut_isu_operand_type_frontier)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma read_type_coverage right index : List.In index indices ->
 all (fun edge => all (fun id => id \in type_targets)
   (selected_edge_type_identifiers edge)) (read_edges right index) = true.
Proof. intro Index. destruct right; finite_index Index index; vm_compute; reflexivity. Qed.

Definition literal_check index :=
 (size (from_nat (literal_width index) index) == literal_width index) &&
 (literal_width index <= 5) &&
 (zext (5-literal_width index) (from_nat (literal_width index) index) == from_nat 5 index) &&
 (index < 32).
Lemma literal_checks : all literal_check (rev indices) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds : all (fun index => index < 32) indices = true.
Proof. vm_compute. reflexivity. Qed.
Lemma forall_take (A:Type) (P:A -> Prop) n items :
 List.Forall P items -> List.Forall P (take n items).
Proof.
 intro All. revert n. induction All as [|head tail Head Tail IH]; intros [|n];
 cbn [take]; constructor; auto.
Qed.

Lemma read_conditions choices phase path te store right index :
 List.In index indices ->
 TE.vtyp (read_index right) te = Fuint 5 ->
 Store.acc (read_index right) store = from_nat 5 index ->
 List.Forall (selected_edge_condition choices phase path te store) (read_edges right index).
Proof.
 intros Index IndexType IndexValue.
 have SelectedBound := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds Index.
 unfold read_edges. constructor; first exact I.
 apply forall_take. apply List.Forall_forall. intros edge Member.
 apply List.in_map_iff in Member as [number [Equal Number]]. subst edge.
 have Check := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ literal_checks Number.
 unfold literal_check in Check.
 move/andP: Check => [/andP [/andP [/eqP Width Bound] /eqP Encoding] NumberBound].
 unfold mux_edge, selected_edge_condition.
 exact (RFReadComparison.RFReadComparison.formal_comparison_index
   choices phase path (LoFormalExpr.LoFormalExpr.NodeBody (mux_identifier right number)) [::0%nat]
   te store (read_parameters right number) index
   IndexType IndexValue Width Bound Encoding SelectedBound NumberBound).
Qed.

Lemma read_equations choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 right index : List.In index indices ->
 List.Forall (selected_edge_equation choices phase [::]
   (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (ActualRegisterLane.ActualRegisterLane.lane_store view)) (read_edges right index).
Proof.
 intros Index. apply List.Forall_forall. intros edge Member.
 have Mapped : List.In (edge_statement edge) (map edge_statement (read_edges right index)).
 { exact (List.in_map edge_statement _ _ Member). }
 rewrite (read_ast right index Index) in Mapped.
 have InNodes : List.In (edge_statement edge) dut_isu_operand_type_nodes.
 { apply (DUTAdd64Membership.selected_nth_member (@Sskip VarOrder.T) dut_isu_operand_type_nodes (read_positions right index)).
   - intros n Position. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (positions_bounded right index Index) Position).
   - exact Mapped. }
 have Equations := dut_isu_operand_view_equations choices phase previous inputs states view.
 have Equation := (proj1 (List.Forall_forall _ _) Equations) (edge_statement edge) InNodes.
 destruct edge; cbn [selected_edge_equation edge_statement] in Equation |- *; try exact Equation; contradiction.
Qed.

Theorem indexed_read choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 right index : List.In index indices ->
 Store.acc (read_index right) (ActualRegisterLane.ActualRegisterLane.lane_store view) = from_nat 5 index ->
 Store.acc (read_output right) (ActualRegisterLane.ActualRegisterLane.lane_store view) =
 LoCircuit.LoCircuit.fit (Fuint 64)
   (Store.acc (bank_register index) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Index Value.
 have Frontier := isu_operand_frontier_types_in_view choices phase previous inputs states view.
 have IndexType : TE.vtyp (read_index right) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5.
 { apply (proj1 (List.Forall_forall _ _) Frontier (read_index right,Fuint 5)).
   destruct right; cbn [read_index isu_operand_frontier_type_frontier List.In]; tauto. }
 have Types : List.Forall (selected_edge_types (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) (read_edges right index).
 { apply (covered_selected_edges_types _ type_targets).
   - exact (read_type_coverage right index Index).
   - apply (checked_type_targets_sound dut_isu_operand_type_frontier dut_isu_operand_type_nodes type_targets (Fuint 64)).
     + exact Frontier.
     + apply (formal_node_equations_give_type_equations choices phase [::] _
         (ActualRegisterLane.ActualRegisterLane.lane_store view)).
       exact (dut_isu_operand_view_equations choices phase previous inputs states view).
     + exact read_type_certificate. }
 apply (selected_path_value choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (ActualRegisterLane.ActualRegisterLane.lane_store view)
   (RefNode (read_output right) (mux_identifier right 31))
   (take (32-index) (map (mux_edge right index) (rev indices))) (bank_register index)).
 - apply selected_path_ready_from_facts.
   + exact Types.
   + exact (read_equations choices phase previous inputs states view right index Index).
   + exact (read_conditions choices phase [::] _ _ right index Index IndexType Value).
 - exact (read_connected right index Index).
Qed.

Lemma shared_lane_read_register index width :
 bank_register index = ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register
   (DUTRFSharedMetadata.DUTRFSharedMetadata.lane index width).
Proof. reflexivity. Qed.
(* The actual queue-to-ISU connections fit the source address to five bits;
   the caller need not supply a bounded index or a word-width assumption. *)
Lemma actual_source_index choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right :
 let word := Store.acc (read_index right) (ActualRegisterLane.ActualRegisterLane.lane_store view) in
 to_nat word < 32 /\ word = from_nat 5 (to_nat word).
Proof.
 cbn zeta.
 have Width : size (Store.acc (read_index right)
   (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
 { have Connection : Store.acc (read_index right) (ActualRegisterLane.ActualRegisterLane.lane_store view) =
     LoCircuit.LoCircuit.fit (Fuint 5)
       (Store.acc (if right then (1206%num) else (1208%num))
         (ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { apply DUTQueueOperandIssueWire.QueueOperandIssueWire.issue_reference;
       destruct right;
       cbn [read_index DUTQueueOperandIssueWire.QueueOperandIssueWire.issue_connections
         DUTQueueOperandIssueTypes.queue_operand_issue_type_frontier List.In]; tauto. }
   rewrite Connection ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   reflexivity. }
 split.
 - have Bound := to_nat_bounded (Store.acc (read_index right)
     (ActualRegisterLane.ActualRegisterLane.lane_store view)).
   by rewrite Width in Bound.
 - have Encoding := from_nat_to_nat (Store.acc (read_index right)
     (ActualRegisterLane.ActualRegisterLane.lane_store view)).
   rewrite Width in Encoding. symmetry. exact Encoding.
Qed.
Print Assumptions indexed_read.
Print Assumptions actual_source_index.
End DUTRFIndexedReadCore.
