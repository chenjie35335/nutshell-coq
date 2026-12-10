From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTRFIndexedReadCore DUTAdd64Cone
 ActualFlatEdgeView ActualRegisterLane DUTISUOperandView DUTISUOperandTypes
 DUTISUOperandFrontier OperandZeroGateNode ALUWritebackPipelineContracts.
Module DUTRFIndexedRead.
Import DUTRFIndexedReadCore.DUTRFIndexedReadCore.

Lemma actual_operand_node choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink body :
 List.In (@Snode VarOrder.T sink body) DUTISUOperandNodes.dut_isu_operand_statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
   (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (ActualRegisterLane.ActualRegisterLane.lane_store view) sink body.
Proof.
 intro Member.
 exact ((proj1 (List.Forall_forall _ _)
   (dut_isu_operand_view_equations choices phase previous inputs states view)) _ Member).
Qed.

Definition zero_guard right : VarOrder.T := if right then (46095%num) else (46146%num).
Definition gated_output right : VarOrder.T := if right then (46090%num) else (46140%num).
Lemma iota_contains n count start :
 Nat.le start n -> Nat.lt n (Nat.add start count) -> List.In n (iota start count).
Proof.
 revert start. induction count as [|count IH]; intros start Lower Upper; first lia.
 cbn [iota]. destruct (Nat.eq_dec start n) as [Same|Different].
 - left. exact Same.
 - right. apply IH; lia.
Qed.

Lemma zero_comparison_value te store source index :
 TE.vtyp source te = Fuint 5 -> Store.acc source store = from_nat 5 index -> index < 32 ->
 LoCircuit.LoCircuit.value
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T source)
   (@Econst VarOrder.T (Fuint 1) [::false])) store te = [::index == 0].
Proof.
 intros SourceType Value Bound.
 rewrite LoExpressionFacts.value_binary.
 cbn [LoFirrtl.type_of_fexpr].
 rewrite SourceType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Value.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite size_from_nat.
 change ([::from_nat 5 index == from_nat 5 0] = [::index == 0]).
 by rewrite (RFReadComparison.RFReadComparison.encoded_five_equal index 0 Bound Logic.eq_refl).
Qed.

Lemma zero_guard_from_index choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 right index : List.In index (iota 0 32) ->
 Store.acc (read_index right) (ActualRegisterLane.ActualRegisterLane.lane_store view) = from_nat 5 index ->
 Store.acc (zero_guard right) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::index == 0].
Proof.
 intros Index Value.
 have IndexType : TE.vtyp (read_index right) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5.
 { apply (proj1 (List.Forall_forall _ _)
     (isu_operand_frontier_types_in_view choices phase previous inputs states view) (read_index right,Fuint 5)).
   destruct right; cbn [read_index isu_operand_frontier_type_frontier List.In]; tauto. }
 have Node : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
   (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (ActualRegisterLane.ActualRegisterLane.lane_store view) (zero_guard right)
   (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (read_index right))
     (@Econst VarOrder.T (Fuint 1) [::false])).
 { apply (actual_operand_node choices phase previous inputs states view).
   destruct right; cbn [zero_guard read_index DUTISUOperandNodes.dut_isu_operand_statements List.In]; tauto. }
 have [_ Equation] := dut_add64_node_legacy_value _ _ _ _ _ _ _ Node (Logic.eq_refl true).
 have Bound : index < 32.
 { cbn [iota List.In] in Index.
   repeat destruct Index as [Equal|Index]; try contradiction; subst index; reflexivity. }
 rewrite Equation. cbn [LoFirrtl.type_of_fexpr].
 rewrite (zero_comparison_value _ _ _ index IndexType Value Bound).
 by case: (index == 0).
Qed.

(* Both complete read ports, BEFORE EX/WB forwarding. The x0 gate is
   architectural zero regardless of the physical slot-zero contents. *)
Theorem actual_gated_bank_read choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right :
 let index := to_nat (Store.acc (read_index right) (ActualRegisterLane.ActualRegisterLane.lane_store view)) in
 Store.acc (gated_output right) (ActualRegisterLane.ActualRegisterLane.lane_store view) =
 if index == 0 then zeros 64 else
 LoCircuit.LoCircuit.fit (Fuint 64)
   (Store.acc (bank_register index) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 cbn zeta. set index := to_nat (Store.acc (read_index right)
   (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have [Bound Encoding] := actual_source_index choices phase previous inputs states view right.
 have Member : List.In index (iota 0 32).
 { apply iota_contains; first lia. apply/ltP. exact Bound. }
 have Guard := zero_guard_from_index choices phase previous inputs states view right index Member Encoding.
 have Node : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
   (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (ActualRegisterLane.ActualRegisterLane.lane_store view) (gated_output right)
   (@Emux VarOrder.T (@Eref VarOrder.T (zero_guard right))
     (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (read_output right))).
 { apply (actual_operand_node choices phase previous inputs states view).
   destruct right; cbn [gated_output zero_guard read_output DUTISUOperandNodes.dut_isu_operand_statements List.In]; tauto. }
 have OutputType : TE.vtyp (read_output right) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply (dut_isu_operand_types_from_formal_node_equations choices phase [::] _
     (ActualRegisterLane.ActualRegisterLane.lane_store view)).
   - exact (isu_operand_frontier_types_in_view choices phase previous inputs states view).
   - exact (dut_isu_operand_view_equations choices phase previous inputs states view).
   - destruct right; cbn [read_output dut_isu_operand_type_targets List.In]; tauto. }
 have Gate := proj2 (operand_zero_gate_node choices phase [::] _ _ _ _ _ (index == 0) Node OutputType Guard).
 rewrite Gate. unfold OperandForwardMux.operand_mask64.
 case Zero: (index == 0); first reflexivity.
 have Nonzero : List.In index indices.
 { unfold indices. apply iota_contains.
   - have Different : index <> 0.
     { intro Equal. rewrite Equal in Zero. discriminate Zero. }
     lia.
   - apply/ltP. exact Bound. }
 rewrite (indexed_read choices phase previous inputs states view right index Nonzero Encoding).
 rewrite -ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Print Assumptions actual_gated_bank_read.

Print Assumptions actual_source_index.
Print Assumptions read_ast.
Print Assumptions indexed_read.
End DUTRFIndexedRead.
