From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 ScoreboardSourceBusyFacts ScoreboardSourceBusyBindings ScoreboardAdmissionBindings
 ScoreboardBusyTypes DUTQueueOperandIssueWire DUTQueueOperandIssueTypes
 RFWriteCone LoExpressionFacts ParameterizedRFTransitionCone.
Module ScoreboardSourceBusyView.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac shift_member := apply NutProof.ScoreboardSourceBusyBindings.ScoreboardSourceBusyBindings.control_equation_pending;
 cbn [NutProof.ScoreboardSourceBusyBindings.ScoreboardSourceBusyBindings.control_equation_statements List.In]; tauto.
Ltac extract_member := apply NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.statement_pending;
 unfold NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.statements, NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.extra, ScoreboardAdmissionCone.ScoreboardAdmissionCone.cone;
 simpl; tauto.
Ltac source_type := apply QueueOperandIssueWire.issue_wire_type;
 cbn [queue_operand_issue_type_frontier List.In]; tauto.
Lemma busy_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (45968%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32.
Proof.
 have Facts := busy_types_in_view choices phase previous inputs states view.
 exact (proj1 (List.Forall_forall _ _) Facts (45968%num,Fuint 32) (or_introl Logic.eq_refl)).
Qed.
Lemma source_width {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) source :
 List.In source [::(8099%num);(8098%num)] ->
 size (Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 move=> Member. cbn [List.In] in Member.
 destruct Member as [Equal|[Equal|Impossible]]; try contradiction; subst source.
 - have Connection : Store.acc (8099%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
     firrtl.LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (1208%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { apply QueueOperandIssueWire.issue_reference;
     [cbn [QueueOperandIssueWire.issue_connections List.In]; tauto |
      cbn [queue_operand_issue_type_frontier List.In]; tauto]. }
   by rewrite Connection NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Connection : Store.acc (8098%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
     firrtl.LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (1206%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { apply QueueOperandIssueWire.issue_reference;
     [cbn [QueueOperandIssueWire.issue_connections List.In]; tauto |
      cbn [queue_operand_issue_type_frontier List.In]; tauto]. }
   by rewrite Connection NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem source_index_properties {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) source :
 List.In source [::(8099%num);(8098%num)] ->
 to_nat (Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) < 32 /\
 from_nat 5 (to_nat (Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Member. have Width := source_width view source Member.
 have Bound := to_nat_bounded (Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Encode := from_nat_to_nat (Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite Width in Bound Encode. exact (conj Bound Encode).
Qed.
Lemma source_busy_read {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) source shifted bit :
 TE.vtyp source (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 ->
 List.In (@Snode VarOrder.T shifted (@Eprim_binop VarOrder.T Bdshr
   (@Eref VarOrder.T (45968%num)) (@Eref VarOrder.T source))) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 List.In (@Snode VarOrder.T bit (@Eprim_unop VarOrder.T (Uextr 0 0)
   (@Eref VarOrder.T shifted))) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 Store.acc bit (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 [::nth false (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
     (to_nat (Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))].
Proof.
 move=> TSource ShiftMember ExtractMember.
 have TBusy := busy_type view.
 have ShiftEquation := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view shifted _ ShiftMember.
 have [_ Shift] := NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ ShiftEquation Logic.eq_refl.
 rewrite value_binary in Shift. cbn [LoFirrtl.type_of_fexpr] in Shift.
 rewrite TBusy TSource !NutProof.RFWriteCone.RFWriteCone.value_ref in Shift.
 change (Store.acc shifted (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (shrB (to_nat (Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
     (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Shift.
 have ExtractEquation := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view bit _ ExtractMember.
 have [_ Extract] := NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ ExtractEquation Logic.eq_refl.
 change (Store.acc bit (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc shifted (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Extract.
 rewrite Extract Shift.
 exact (ScoreboardSourceBusyFacts.ScoreboardSourceBusyFacts.busy_read_value _ _).
Qed.
Theorem src1_busy_value {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46197%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 [::nth false (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   (to_nat (Store.acc (8099%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))].
Proof.
 apply (source_busy_read view (8099%num) (46198%num) (46197%num));
 [source_type | shift_member | extract_member].
Qed.
Theorem src2_busy_value {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46193%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 [::nth false (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   (to_nat (Store.acc (8098%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))].
Proof.
 apply (source_busy_read view (8098%num) (46194%num) (46193%num));
 [source_type | shift_member | extract_member].
Qed.
Theorem src1_busy_clear {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46197%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 nth false (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   (to_nat (Store.acc (8099%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = false.
Proof. rewrite (src1_busy_value view). by move=> [= Equal]. Qed.
Theorem src2_busy_clear {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46193%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 nth false (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   (to_nat (Store.acc (8098%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = false.
Proof. rewrite (src2_busy_value view). by move=> [= Equal]. Qed.
Print Assumptions source_index_properties.
Print Assumptions src1_busy_value.
Print Assumptions src2_busy_value.
Print Assumptions src1_busy_clear.
Print Assumptions src2_busy_clear.
End ScoreboardSourceBusyView.
