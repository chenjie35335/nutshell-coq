From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineHitBindings ActualRegisterLane ParameterizedRFTransitionCone MemoryQueueControlStep.
Module DUTMemoryQueryHitVector.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Views.
Context{choices phase0 previous0 inputs0 states0 phase1 previous1 inputs1 states1}
 (left:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase0 previous0 inputs0 states0)
 (right:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase1 previous1 inputs1 states1).
Definition same_field n := TE.vtyp n(ActualFlatEdgeView.ActualFlatEdgeView.view_types left)=TE.vtyp n(ActualFlatEdgeView.ActualFlatEdgeView.view_types right) /\ Store.acc n(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc n(ActualRegisterLane.ActualRegisterLane.lane_store right).
Lemma node_5474: same_field 3611%num ->same_field 5474%num.
Proof.
 move=> [T3611 V3611].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5474%num (@Eref VarOrder.T (3611%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 0(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5474%num (@Eref VarOrder.T (3611%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5474%num (@Eref VarOrder.T (3611%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 0(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5474%num (@Eref VarOrder.T (3611%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3611.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3611 ?V3611.
Qed.
Lemma node_5473: same_field 5474%num ->same_field 5473%num.
Proof.
 move=> [T5474 V5474].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5473%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5474%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 1(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5473%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5474%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5473%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5474%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 1(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5473%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5474%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5474.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5474 ?V5474.
Qed.
Lemma node_5472: same_field 5473%num ->same_field 5472%num.
Proof.
 move=> [T5473 V5473].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5472%num (@Eref VarOrder.T (5473%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 2(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5472%num (@Eref VarOrder.T (5473%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5472%num (@Eref VarOrder.T (5473%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 2(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5472%num (@Eref VarOrder.T (5473%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5473.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5473 ?V5473.
Qed.
Lemma node_5471: same_field 5472%num ->same_field 5471%num.
Proof.
 move=> [T5472 V5472].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5471%num (@Eref VarOrder.T (5472%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 3(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5471%num (@Eref VarOrder.T (5472%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5471%num (@Eref VarOrder.T (5472%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 3(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5471%num (@Eref VarOrder.T (5472%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5472.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5472 ?V5472.
Qed.
Lemma node_5467: same_field 5471%num ->same_field 5467%num.
Proof.
 move=> [T5471 V5471].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5467%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5471%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 4(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5467%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5471%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5467%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5471%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 4(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5467%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5471%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5471.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5471 ?V5471.
Qed.
Lemma node_5466: same_field 5467%num ->same_field 5466%num.
Proof.
 move=> [T5467 V5467].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5466%num (@Eref VarOrder.T (5467%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 5(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5466%num (@Eref VarOrder.T (5467%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5466%num (@Eref VarOrder.T (5467%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 5(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5466%num (@Eref VarOrder.T (5467%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5467.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5467 ?V5467.
Qed.
Lemma node_5470: same_field 3611%num ->same_field 5470%num.
Proof.
 move=> [T3611 V3611].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5470%num (@Eref VarOrder.T (3611%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 6(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5470%num (@Eref VarOrder.T (3611%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5470%num (@Eref VarOrder.T (3611%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 6(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5470%num (@Eref VarOrder.T (3611%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3611.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3611 ?V3611.
Qed.
Lemma node_5469: same_field 5470%num ->same_field 5469%num.
Proof.
 move=> [T5470 V5470].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5469%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5470%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 7(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5469%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5470%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5469%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5470%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 7(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5469%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5470%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5470.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5470 ?V5470.
Qed.
Lemma node_5468: same_field 5469%num ->same_field 5468%num.
Proof.
 move=> [T5469 V5469].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5468%num (@Eref VarOrder.T (5469%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 8(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5468%num (@Eref VarOrder.T (5469%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5468%num (@Eref VarOrder.T (5469%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 8(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5468%num (@Eref VarOrder.T (5469%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5469.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5469 ?V5469.
Qed.
Lemma node_5551: same_field 3603%num ->same_field 5551%num.
Proof.
 move=> [T3603 V3603].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5551%num (@Eref VarOrder.T (3603%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 9(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5551%num (@Eref VarOrder.T (3603%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5551%num (@Eref VarOrder.T (3603%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 9(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5551%num (@Eref VarOrder.T (3603%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3603.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3603 ?V3603.
Qed.
Lemma node_5544: same_field 5551%num ->same_field 5544%num.
Proof.
 move=> [T5551 V5551].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5544%num (@Eprim_unop VarOrder.T (Uextr 59 44) (@Eref VarOrder.T (5551%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 10(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5544%num (@Eprim_unop VarOrder.T (Uextr 59 44) (@Eref VarOrder.T (5551%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5544%num (@Eprim_unop VarOrder.T (Uextr 59 44) (@Eref VarOrder.T (5551%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 10(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5544%num (@Eprim_unop VarOrder.T (Uextr 59 44) (@Eref VarOrder.T (5551%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5551.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5551 ?V5551.
Qed.
Lemma node_4993: same_field 5544%num ->same_field 4993%num.
Proof.
 move=> [T5544 V5544].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 4993%num (@Eref VarOrder.T (5544%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 11(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)4993%num (@Eref VarOrder.T (5544%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 4993%num (@Eref VarOrder.T (5544%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 11(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)4993%num (@Eref VarOrder.T (5544%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5544.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5544 ?V5544.
Qed.
Lemma node_5465: same_field 5468%num ->same_field 4993%num ->same_field 5465%num.
Proof.
 move=> [T5468 V5468] [T4993 V4993].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5465%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5468%num)) (@Eref VarOrder.T (4993%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 12(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5465%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5468%num)) (@Eref VarOrder.T (4993%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5465%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5468%num)) (@Eref VarOrder.T (4993%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 12(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5465%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5468%num)) (@Eref VarOrder.T (4993%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5468 ?T4993.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5468 ?V5468 ?T4993 ?V4993.
Qed.
Lemma node_5452: same_field 5466%num ->same_field 5465%num ->same_field 5452%num.
Proof.
 move=> [T5466 V5466] [T5465 V5465].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5452%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5466%num)) (@Eref VarOrder.T (5465%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 13(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5452%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5466%num)) (@Eref VarOrder.T (5465%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5452%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5466%num)) (@Eref VarOrder.T (5465%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 13(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5452%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5466%num)) (@Eref VarOrder.T (5465%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5466 ?T5465.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5466 ?V5466 ?T5465 ?V5465.
Qed.
Lemma node_5464: same_field 3611%num ->same_field 5464%num.
Proof.
 move=> [T3611 V3611].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5464%num (@Eref VarOrder.T (3611%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 14(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5464%num (@Eref VarOrder.T (3611%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5464%num (@Eref VarOrder.T (3611%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 14(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5464%num (@Eref VarOrder.T (3611%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3611.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3611 ?V3611.
Qed.
Lemma node_5461: same_field 5464%num ->same_field 5461%num.
Proof.
 move=> [T5464 V5464].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5461%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5464%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 15(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5461%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5464%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5461%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5464%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 15(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5461%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5464%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5464.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5464 ?V5464.
Qed.
Lemma node_5457: same_field 5461%num ->same_field 5457%num.
Proof.
 move=> [T5461 V5461].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5457%num (@Eref VarOrder.T (5461%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 16(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5457%num (@Eref VarOrder.T (5461%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5457%num (@Eref VarOrder.T (5461%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 16(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5457%num (@Eref VarOrder.T (5461%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5461.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5461 ?V5461.
Qed.
Lemma node_5459: same_field 5457%num ->same_field 5459%num.
Proof.
 move=> [T5457 V5457].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5459%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5457%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 17(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5459%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5457%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5459%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5457%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 17(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5459%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5457%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5457.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5457 ?V5457.
Qed.
Lemma node_5463: same_field 3611%num ->same_field 5463%num.
Proof.
 move=> [T3611 V3611].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5463%num (@Eref VarOrder.T (3611%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 18(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5463%num (@Eref VarOrder.T (3611%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5463%num (@Eref VarOrder.T (3611%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 18(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5463%num (@Eref VarOrder.T (3611%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3611.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3611 ?V3611.
Qed.
Lemma node_5460: same_field 5463%num ->same_field 5460%num.
Proof.
 move=> [T5463 V5463].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5460%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5463%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 19(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5460%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5463%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5460%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5463%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 19(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5460%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5463%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5463.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5463 ?V5463.
Qed.
Lemma node_5458: same_field 5460%num ->same_field 5458%num.
Proof.
 move=> [T5460 V5460].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5458%num (@Eref VarOrder.T (5460%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 20(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5458%num (@Eref VarOrder.T (5460%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5458%num (@Eref VarOrder.T (5460%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 20(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5458%num (@Eref VarOrder.T (5460%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5460.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5460 ?V5460.
Qed.
Lemma node_5454: same_field 5459%num ->same_field 5458%num ->same_field 5454%num.
Proof.
 move=> [T5459 V5459] [T5458 V5458].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5454%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5459%num)) (@Eref VarOrder.T (5458%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 21(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5454%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5459%num)) (@Eref VarOrder.T (5458%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5454%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5459%num)) (@Eref VarOrder.T (5458%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 21(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5454%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5459%num)) (@Eref VarOrder.T (5458%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5459 ?T5458.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5459 ?V5459 ?T5458 ?V5458.
Qed.
Lemma node_5456: same_field 5457%num ->same_field 5456%num.
Proof.
 move=> [T5457 V5457].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5456%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5457%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 22(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5456%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5457%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5456%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5457%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 22(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5456%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5457%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5457.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5457 ?V5457.
Qed.
Lemma node_5555: same_field 3621%num ->same_field 5555%num.
Proof.
 move=> [T3621 V3621].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5555%num (@Eref VarOrder.T (3621%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 23(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5555%num (@Eref VarOrder.T (3621%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5555%num (@Eref VarOrder.T (3621%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 23(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5555%num (@Eref VarOrder.T (3621%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3621.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3621 ?V3621.
Qed.
Lemma node_5554: same_field 5555%num ->same_field 5554%num.
Proof.
 move=> [T5555 V5555].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5554%num (@Eprim_unop VarOrder.T (Uextr 38 12) (@Eref VarOrder.T (5555%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 24(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5554%num (@Eprim_unop VarOrder.T (Uextr 38 12) (@Eref VarOrder.T (5555%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5554%num (@Eprim_unop VarOrder.T (Uextr 38 12) (@Eref VarOrder.T (5555%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 24(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5554%num (@Eprim_unop VarOrder.T (Uextr 38 12) (@Eref VarOrder.T (5555%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5555.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5555 ?V5555.
Qed.
Lemma node_5553: same_field 5554%num ->same_field 5553%num.
Proof.
 move=> [T5554 V5554].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5553%num (@Eref VarOrder.T (5554%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 25(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5553%num (@Eref VarOrder.T (5554%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5553%num (@Eref VarOrder.T (5554%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 25(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5553%num (@Eref VarOrder.T (5554%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5554.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5554 ?V5554.
Qed.
Lemma node_5552: same_field 5553%num ->same_field 5552%num.
Proof.
 move=> [T5553 V5553].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5552%num (@Eref VarOrder.T (5553%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 26(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5552%num (@Eref VarOrder.T (5553%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5552%num (@Eref VarOrder.T (5553%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 26(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5552%num (@Eref VarOrder.T (5553%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5553.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5553 ?V5553.
Qed.
Lemma node_5537: same_field 5552%num ->same_field 5537%num.
Proof.
 move=> [T5552 V5552].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5537%num (@Eprim_unop VarOrder.T (Uextr 26 18) (@Eref VarOrder.T (5552%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 27(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5537%num (@Eprim_unop VarOrder.T (Uextr 26 18) (@Eref VarOrder.T (5552%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5537%num (@Eprim_unop VarOrder.T (Uextr 26 18) (@Eref VarOrder.T (5552%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 27(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5537%num (@Eprim_unop VarOrder.T (Uextr 26 18) (@Eref VarOrder.T (5552%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5552.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5552 ?V5552.
Qed.
Lemma node_4999: same_field 5537%num ->same_field 4999%num.
Proof.
 move=> [T5537 V5537].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 4999%num (@Eref VarOrder.T (5537%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 28(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)4999%num (@Eref VarOrder.T (5537%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 4999%num (@Eref VarOrder.T (5537%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 28(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)4999%num (@Eref VarOrder.T (5537%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5537.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5537 ?V5537.
Qed.
Lemma node_5536: same_field 5552%num ->same_field 5536%num.
Proof.
 move=> [T5552 V5552].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5536%num (@Eprim_unop VarOrder.T (Uextr 17 9) (@Eref VarOrder.T (5552%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 29(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5536%num (@Eprim_unop VarOrder.T (Uextr 17 9) (@Eref VarOrder.T (5552%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5536%num (@Eprim_unop VarOrder.T (Uextr 17 9) (@Eref VarOrder.T (5552%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 29(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5536%num (@Eprim_unop VarOrder.T (Uextr 17 9) (@Eref VarOrder.T (5552%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5552.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5552 ?V5552.
Qed.
Lemma node_4998: same_field 5536%num ->same_field 4998%num.
Proof.
 move=> [T5536 V5536].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 4998%num (@Eref VarOrder.T (5536%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 30(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)4998%num (@Eref VarOrder.T (5536%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 4998%num (@Eref VarOrder.T (5536%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 30(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)4998%num (@Eref VarOrder.T (5536%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5536.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5536 ?V5536.
Qed.
Lemma node_5462: same_field 4999%num ->same_field 4998%num ->same_field 5462%num.
Proof.
 move=> [T4999 V4999] [T4998 V4998].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5462%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 31(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5462%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5462%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 31(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5462%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4999 ?T4998.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4999 ?V4999 ?T4998 ?V4998.
Qed.
Lemma node_5535: same_field 5552%num ->same_field 5535%num.
Proof.
 move=> [T5552 V5552].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5535%num (@Eprim_unop VarOrder.T (Uextr 8 0) (@Eref VarOrder.T (5552%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 32(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5535%num (@Eprim_unop VarOrder.T (Uextr 8 0) (@Eref VarOrder.T (5552%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5535%num (@Eprim_unop VarOrder.T (Uextr 8 0) (@Eref VarOrder.T (5552%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 32(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5535%num (@Eprim_unop VarOrder.T (Uextr 8 0) (@Eref VarOrder.T (5552%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5552.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5552 ?V5552.
Qed.
Lemma node_4996: same_field 5535%num ->same_field 4996%num.
Proof.
 move=> [T5535 V5535].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 4996%num (@Eref VarOrder.T (5535%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 33(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)4996%num (@Eref VarOrder.T (5535%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 4996%num (@Eref VarOrder.T (5535%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 33(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)4996%num (@Eref VarOrder.T (5535%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5535.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5535 ?V5535.
Qed.
Lemma node_5455: same_field 5462%num ->same_field 4996%num ->same_field 5455%num.
Proof.
 move=> [T5462 V5462] [T4996 V4996].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5455%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5462%num)) (@Eref VarOrder.T (4996%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 34(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5455%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5462%num)) (@Eref VarOrder.T (4996%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5455%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5462%num)) (@Eref VarOrder.T (4996%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 34(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5455%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5462%num)) (@Eref VarOrder.T (4996%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5462 ?T4996.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5462 ?V5462 ?T4996 ?V4996.
Qed.
Lemma node_5453: same_field 5456%num ->same_field 5455%num ->same_field 5453%num.
Proof.
 move=> [T5456 V5456] [T5455 V5455].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5453%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5456%num)) (@Eref VarOrder.T (5455%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 35(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5453%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5456%num)) (@Eref VarOrder.T (5455%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5453%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5456%num)) (@Eref VarOrder.T (5455%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 35(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5453%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5456%num)) (@Eref VarOrder.T (5455%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5456 ?T5455.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5456 ?V5456 ?T5455 ?V5455.
Qed.
Lemma node_5451: same_field 5454%num ->same_field 5453%num ->same_field 5451%num.
Proof.
 move=> [T5454 V5454] [T5453 V5453].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5451%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5454%num)) (@Eref VarOrder.T (5453%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 36(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5451%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5454%num)) (@Eref VarOrder.T (5453%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5451%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5454%num)) (@Eref VarOrder.T (5453%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 36(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5451%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5454%num)) (@Eref VarOrder.T (5453%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5454 ?T5453.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5454 ?V5454 ?T5453 ?V5453.
Qed.
Lemma node_5446: same_field 5452%num ->same_field 5451%num ->same_field 5446%num.
Proof.
 move=> [T5452 V5452] [T5451 V5451].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5446%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5452%num)) (@Eref VarOrder.T (5451%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 37(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5446%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5452%num)) (@Eref VarOrder.T (5451%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5446%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5452%num)) (@Eref VarOrder.T (5451%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 37(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5446%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5452%num)) (@Eref VarOrder.T (5451%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5452 ?T5451.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5452 ?V5452 ?T5451 ?V5451.
Qed.
Lemma node_5444: same_field 5446%num ->same_field 5444%num.
Proof.
 move=> [T5446 V5446].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5444%num (@Eref VarOrder.T (5446%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 38(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5444%num (@Eref VarOrder.T (5446%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5444%num (@Eref VarOrder.T (5446%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 38(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5444%num (@Eref VarOrder.T (5446%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5446.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5446 ?V5446.
Qed.
Lemma node_5498: same_field 3612%num ->same_field 5498%num.
Proof.
 move=> [T3612 V3612].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5498%num (@Eref VarOrder.T (3612%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 39(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5498%num (@Eref VarOrder.T (3612%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5498%num (@Eref VarOrder.T (3612%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 39(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5498%num (@Eref VarOrder.T (3612%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3612.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3612 ?V3612.
Qed.
Lemma node_5497: same_field 5498%num ->same_field 5497%num.
Proof.
 move=> [T5498 V5498].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5497%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5498%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 40(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5497%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5498%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5497%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5498%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 40(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5497%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5498%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5498.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5498 ?V5498.
Qed.
Lemma node_5496: same_field 5497%num ->same_field 5496%num.
Proof.
 move=> [T5497 V5497].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5496%num (@Eref VarOrder.T (5497%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 41(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5496%num (@Eref VarOrder.T (5497%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5496%num (@Eref VarOrder.T (5497%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 41(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5496%num (@Eref VarOrder.T (5497%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5497.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5497 ?V5497.
Qed.
Lemma node_5495: same_field 5496%num ->same_field 5495%num.
Proof.
 move=> [T5496 V5496].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5495%num (@Eref VarOrder.T (5496%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 42(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5495%num (@Eref VarOrder.T (5496%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5495%num (@Eref VarOrder.T (5496%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 42(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5495%num (@Eref VarOrder.T (5496%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5496.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5496 ?V5496.
Qed.
Lemma node_5491: same_field 5495%num ->same_field 5491%num.
Proof.
 move=> [T5495 V5495].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5491%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5495%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 43(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5491%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5495%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5491%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5495%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 43(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5491%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5495%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5495.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5495 ?V5495.
Qed.
Lemma node_5490: same_field 5491%num ->same_field 5490%num.
Proof.
 move=> [T5491 V5491].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5490%num (@Eref VarOrder.T (5491%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 44(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5490%num (@Eref VarOrder.T (5491%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5490%num (@Eref VarOrder.T (5491%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 44(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5490%num (@Eref VarOrder.T (5491%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5491.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5491 ?V5491.
Qed.
Lemma node_5494: same_field 3612%num ->same_field 5494%num.
Proof.
 move=> [T3612 V3612].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5494%num (@Eref VarOrder.T (3612%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 45(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5494%num (@Eref VarOrder.T (3612%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5494%num (@Eref VarOrder.T (3612%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 45(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5494%num (@Eref VarOrder.T (3612%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3612.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3612 ?V3612.
Qed.
Lemma node_5493: same_field 5494%num ->same_field 5493%num.
Proof.
 move=> [T5494 V5494].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5493%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5494%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 46(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5493%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5494%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5493%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5494%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 46(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5493%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5494%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5494.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5494 ?V5494.
Qed.
Lemma node_5492: same_field 5493%num ->same_field 5492%num.
Proof.
 move=> [T5493 V5493].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5492%num (@Eref VarOrder.T (5493%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 47(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5492%num (@Eref VarOrder.T (5493%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5492%num (@Eref VarOrder.T (5493%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 47(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5492%num (@Eref VarOrder.T (5493%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5493.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5493 ?V5493.
Qed.
Lemma node_5489: same_field 5492%num ->same_field 4993%num ->same_field 5489%num.
Proof.
 move=> [T5492 V5492] [T4993 V4993].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5489%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5492%num)) (@Eref VarOrder.T (4993%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 48(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5489%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5492%num)) (@Eref VarOrder.T (4993%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5489%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5492%num)) (@Eref VarOrder.T (4993%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 48(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5489%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5492%num)) (@Eref VarOrder.T (4993%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5492 ?T4993.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5492 ?V5492 ?T4993 ?V4993.
Qed.
Lemma node_5476: same_field 5490%num ->same_field 5489%num ->same_field 5476%num.
Proof.
 move=> [T5490 V5490] [T5489 V5489].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5476%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5490%num)) (@Eref VarOrder.T (5489%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 49(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5476%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5490%num)) (@Eref VarOrder.T (5489%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5476%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5490%num)) (@Eref VarOrder.T (5489%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 49(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5476%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5490%num)) (@Eref VarOrder.T (5489%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5490 ?T5489.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5490 ?V5490 ?T5489 ?V5489.
Qed.
Lemma node_5488: same_field 3612%num ->same_field 5488%num.
Proof.
 move=> [T3612 V3612].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5488%num (@Eref VarOrder.T (3612%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 50(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5488%num (@Eref VarOrder.T (3612%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5488%num (@Eref VarOrder.T (3612%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 50(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5488%num (@Eref VarOrder.T (3612%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3612.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3612 ?V3612.
Qed.
Lemma node_5485: same_field 5488%num ->same_field 5485%num.
Proof.
 move=> [T5488 V5488].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5485%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5488%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 51(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5485%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5488%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5485%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5488%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 51(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5485%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5488%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5488.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5488 ?V5488.
Qed.
Lemma node_5481: same_field 5485%num ->same_field 5481%num.
Proof.
 move=> [T5485 V5485].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5481%num (@Eref VarOrder.T (5485%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 52(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5481%num (@Eref VarOrder.T (5485%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5481%num (@Eref VarOrder.T (5485%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 52(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5481%num (@Eref VarOrder.T (5485%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5485.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5485 ?V5485.
Qed.
Lemma node_5483: same_field 5481%num ->same_field 5483%num.
Proof.
 move=> [T5481 V5481].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5483%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5481%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 53(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5483%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5481%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5483%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5481%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 53(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5483%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5481%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5481.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5481 ?V5481.
Qed.
Lemma node_5487: same_field 3612%num ->same_field 5487%num.
Proof.
 move=> [T3612 V3612].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5487%num (@Eref VarOrder.T (3612%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 54(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5487%num (@Eref VarOrder.T (3612%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5487%num (@Eref VarOrder.T (3612%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 54(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5487%num (@Eref VarOrder.T (3612%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3612.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3612 ?V3612.
Qed.
Lemma node_5484: same_field 5487%num ->same_field 5484%num.
Proof.
 move=> [T5487 V5487].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5484%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5487%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 55(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5484%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5487%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5484%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5487%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 55(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5484%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5487%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5487.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5487 ?V5487.
Qed.
Lemma node_5482: same_field 5484%num ->same_field 5482%num.
Proof.
 move=> [T5484 V5484].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5482%num (@Eref VarOrder.T (5484%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 56(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5482%num (@Eref VarOrder.T (5484%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5482%num (@Eref VarOrder.T (5484%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 56(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5482%num (@Eref VarOrder.T (5484%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5484.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5484 ?V5484.
Qed.
Lemma node_5478: same_field 5483%num ->same_field 5482%num ->same_field 5478%num.
Proof.
 move=> [T5483 V5483] [T5482 V5482].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5478%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5483%num)) (@Eref VarOrder.T (5482%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 57(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5478%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5483%num)) (@Eref VarOrder.T (5482%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5478%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5483%num)) (@Eref VarOrder.T (5482%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 57(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5478%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5483%num)) (@Eref VarOrder.T (5482%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5483 ?T5482.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5483 ?V5483 ?T5482 ?V5482.
Qed.
Lemma node_5480: same_field 5481%num ->same_field 5480%num.
Proof.
 move=> [T5481 V5481].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5480%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5481%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 58(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5480%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5481%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5480%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5481%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 58(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5480%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5481%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5481.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5481 ?V5481.
Qed.
Lemma node_5486: same_field 4999%num ->same_field 4998%num ->same_field 5486%num.
Proof.
 move=> [T4999 V4999] [T4998 V4998].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5486%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 59(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5486%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5486%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 59(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5486%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4999 ?T4998.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4999 ?V4999 ?T4998 ?V4998.
Qed.
Lemma node_5479: same_field 5486%num ->same_field 4996%num ->same_field 5479%num.
Proof.
 move=> [T5486 V5486] [T4996 V4996].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5479%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5486%num)) (@Eref VarOrder.T (4996%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 60(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5479%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5486%num)) (@Eref VarOrder.T (4996%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5479%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5486%num)) (@Eref VarOrder.T (4996%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 60(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5479%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5486%num)) (@Eref VarOrder.T (4996%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5486 ?T4996.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5486 ?V5486 ?T4996 ?V4996.
Qed.
Lemma node_5477: same_field 5480%num ->same_field 5479%num ->same_field 5477%num.
Proof.
 move=> [T5480 V5480] [T5479 V5479].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5477%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5480%num)) (@Eref VarOrder.T (5479%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 61(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5477%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5480%num)) (@Eref VarOrder.T (5479%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5477%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5480%num)) (@Eref VarOrder.T (5479%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 61(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5477%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5480%num)) (@Eref VarOrder.T (5479%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5480 ?T5479.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5480 ?V5480 ?T5479 ?V5479.
Qed.
Lemma node_5475: same_field 5478%num ->same_field 5477%num ->same_field 5475%num.
Proof.
 move=> [T5478 V5478] [T5477 V5477].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5475%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5478%num)) (@Eref VarOrder.T (5477%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 62(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5475%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5478%num)) (@Eref VarOrder.T (5477%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5475%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5478%num)) (@Eref VarOrder.T (5477%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 62(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5475%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5478%num)) (@Eref VarOrder.T (5477%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5478 ?T5477.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5478 ?V5478 ?T5477 ?V5477.
Qed.
Lemma node_5445: same_field 5476%num ->same_field 5475%num ->same_field 5445%num.
Proof.
 move=> [T5476 V5476] [T5475 V5475].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5445%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5476%num)) (@Eref VarOrder.T (5475%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 63(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5445%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5476%num)) (@Eref VarOrder.T (5475%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5445%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5476%num)) (@Eref VarOrder.T (5475%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 63(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5445%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5476%num)) (@Eref VarOrder.T (5475%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5476 ?T5475.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5476 ?V5476 ?T5475 ?V5475.
Qed.
Lemma node_5443: same_field 5445%num ->same_field 5443%num.
Proof.
 move=> [T5445 V5445].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5443%num (@Eref VarOrder.T (5445%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 64(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5443%num (@Eref VarOrder.T (5445%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5443%num (@Eref VarOrder.T (5445%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 64(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5443%num (@Eref VarOrder.T (5445%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5445.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5445 ?V5445.
Qed.
Lemma node_5442: same_field 5444%num ->same_field 5443%num ->same_field 5442%num.
Proof.
 move=> [T5444 V5444] [T5443 V5443].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5442%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5444%num)) (@Eref VarOrder.T (5443%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 65(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5442%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5444%num)) (@Eref VarOrder.T (5443%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5442%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5444%num)) (@Eref VarOrder.T (5443%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 65(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5442%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5444%num)) (@Eref VarOrder.T (5443%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5444 ?T5443.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5444 ?V5444 ?T5443 ?V5443.
Qed.
Lemma node_5522: same_field 3613%num ->same_field 5522%num.
Proof.
 move=> [T3613 V3613].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5522%num (@Eref VarOrder.T (3613%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 66(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5522%num (@Eref VarOrder.T (3613%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5522%num (@Eref VarOrder.T (3613%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 66(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5522%num (@Eref VarOrder.T (3613%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3613.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3613 ?V3613.
Qed.
Lemma node_5521: same_field 5522%num ->same_field 5521%num.
Proof.
 move=> [T5522 V5522].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5521%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5522%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 67(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5521%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5522%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5521%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5522%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 67(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5521%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5522%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5522.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5522 ?V5522.
Qed.
Lemma node_5520: same_field 5521%num ->same_field 5520%num.
Proof.
 move=> [T5521 V5521].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5520%num (@Eref VarOrder.T (5521%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 68(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5520%num (@Eref VarOrder.T (5521%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5520%num (@Eref VarOrder.T (5521%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 68(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5520%num (@Eref VarOrder.T (5521%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5521.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5521 ?V5521.
Qed.
Lemma node_5519: same_field 5520%num ->same_field 5519%num.
Proof.
 move=> [T5520 V5520].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5519%num (@Eref VarOrder.T (5520%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 69(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5519%num (@Eref VarOrder.T (5520%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5519%num (@Eref VarOrder.T (5520%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 69(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5519%num (@Eref VarOrder.T (5520%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5520.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5520 ?V5520.
Qed.
Lemma node_5515: same_field 5519%num ->same_field 5515%num.
Proof.
 move=> [T5519 V5519].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5515%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5519%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 70(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5515%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5519%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5515%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5519%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 70(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5515%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5519%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5519.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5519 ?V5519.
Qed.
Lemma node_5514: same_field 5515%num ->same_field 5514%num.
Proof.
 move=> [T5515 V5515].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5514%num (@Eref VarOrder.T (5515%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 71(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5514%num (@Eref VarOrder.T (5515%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5514%num (@Eref VarOrder.T (5515%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 71(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5514%num (@Eref VarOrder.T (5515%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5515.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5515 ?V5515.
Qed.
Lemma node_5518: same_field 3613%num ->same_field 5518%num.
Proof.
 move=> [T3613 V3613].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5518%num (@Eref VarOrder.T (3613%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 72(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5518%num (@Eref VarOrder.T (3613%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5518%num (@Eref VarOrder.T (3613%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 72(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5518%num (@Eref VarOrder.T (3613%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3613.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3613 ?V3613.
Qed.
Lemma node_5517: same_field 5518%num ->same_field 5517%num.
Proof.
 move=> [T5518 V5518].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5517%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5518%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 73(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5517%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5518%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5517%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5518%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 73(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5517%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5518%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5518.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5518 ?V5518.
Qed.
Lemma node_5516: same_field 5517%num ->same_field 5516%num.
Proof.
 move=> [T5517 V5517].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5516%num (@Eref VarOrder.T (5517%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 74(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5516%num (@Eref VarOrder.T (5517%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5516%num (@Eref VarOrder.T (5517%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 74(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5516%num (@Eref VarOrder.T (5517%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5517.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5517 ?V5517.
Qed.
Lemma node_5513: same_field 5516%num ->same_field 4993%num ->same_field 5513%num.
Proof.
 move=> [T5516 V5516] [T4993 V4993].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5513%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5516%num)) (@Eref VarOrder.T (4993%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 75(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5513%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5516%num)) (@Eref VarOrder.T (4993%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5513%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5516%num)) (@Eref VarOrder.T (4993%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 75(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5513%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5516%num)) (@Eref VarOrder.T (4993%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5516 ?T4993.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5516 ?V5516 ?T4993 ?V4993.
Qed.
Lemma node_5500: same_field 5514%num ->same_field 5513%num ->same_field 5500%num.
Proof.
 move=> [T5514 V5514] [T5513 V5513].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5500%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5514%num)) (@Eref VarOrder.T (5513%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 76(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5500%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5514%num)) (@Eref VarOrder.T (5513%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5500%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5514%num)) (@Eref VarOrder.T (5513%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 76(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5500%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5514%num)) (@Eref VarOrder.T (5513%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5514 ?T5513.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5514 ?V5514 ?T5513 ?V5513.
Qed.
Lemma node_5512: same_field 3613%num ->same_field 5512%num.
Proof.
 move=> [T3613 V3613].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5512%num (@Eref VarOrder.T (3613%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 77(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5512%num (@Eref VarOrder.T (3613%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5512%num (@Eref VarOrder.T (3613%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 77(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5512%num (@Eref VarOrder.T (3613%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3613.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3613 ?V3613.
Qed.
Lemma node_5509: same_field 5512%num ->same_field 5509%num.
Proof.
 move=> [T5512 V5512].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5509%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5512%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 78(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5509%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5512%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5509%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5512%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 78(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5509%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5512%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5512.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5512 ?V5512.
Qed.
Lemma node_5505: same_field 5509%num ->same_field 5505%num.
Proof.
 move=> [T5509 V5509].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5505%num (@Eref VarOrder.T (5509%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 79(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5505%num (@Eref VarOrder.T (5509%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5505%num (@Eref VarOrder.T (5509%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 79(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5505%num (@Eref VarOrder.T (5509%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5509.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5509 ?V5509.
Qed.
Lemma node_5507: same_field 5505%num ->same_field 5507%num.
Proof.
 move=> [T5505 V5505].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5507%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5505%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 80(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5507%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5505%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5507%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5505%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 80(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5507%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5505%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5505.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5505 ?V5505.
Qed.
Lemma node_5511: same_field 3613%num ->same_field 5511%num.
Proof.
 move=> [T3613 V3613].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5511%num (@Eref VarOrder.T (3613%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 81(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5511%num (@Eref VarOrder.T (3613%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5511%num (@Eref VarOrder.T (3613%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 81(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5511%num (@Eref VarOrder.T (3613%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3613.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3613 ?V3613.
Qed.
Lemma node_5508: same_field 5511%num ->same_field 5508%num.
Proof.
 move=> [T5511 V5511].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5508%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5511%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 82(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5508%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5511%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5508%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5511%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 82(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5508%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5511%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5511.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5511 ?V5511.
Qed.
Lemma node_5506: same_field 5508%num ->same_field 5506%num.
Proof.
 move=> [T5508 V5508].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5506%num (@Eref VarOrder.T (5508%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 83(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5506%num (@Eref VarOrder.T (5508%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5506%num (@Eref VarOrder.T (5508%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 83(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5506%num (@Eref VarOrder.T (5508%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5508.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5508 ?V5508.
Qed.
Lemma node_5502: same_field 5507%num ->same_field 5506%num ->same_field 5502%num.
Proof.
 move=> [T5507 V5507] [T5506 V5506].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5502%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5507%num)) (@Eref VarOrder.T (5506%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 84(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5502%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5507%num)) (@Eref VarOrder.T (5506%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5502%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5507%num)) (@Eref VarOrder.T (5506%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 84(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5502%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5507%num)) (@Eref VarOrder.T (5506%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5507 ?T5506.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5507 ?V5507 ?T5506 ?V5506.
Qed.
Lemma node_5504: same_field 5505%num ->same_field 5504%num.
Proof.
 move=> [T5505 V5505].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5504%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5505%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 85(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5504%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5505%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5504%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5505%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 85(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5504%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5505%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5505.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5505 ?V5505.
Qed.
Lemma node_5510: same_field 4999%num ->same_field 4998%num ->same_field 5510%num.
Proof.
 move=> [T4999 V4999] [T4998 V4998].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5510%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 86(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5510%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5510%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 86(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5510%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4999 ?T4998.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4999 ?V4999 ?T4998 ?V4998.
Qed.
Lemma node_5503: same_field 5510%num ->same_field 4996%num ->same_field 5503%num.
Proof.
 move=> [T5510 V5510] [T4996 V4996].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5503%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5510%num)) (@Eref VarOrder.T (4996%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 87(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5503%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5510%num)) (@Eref VarOrder.T (4996%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5503%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5510%num)) (@Eref VarOrder.T (4996%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 87(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5503%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5510%num)) (@Eref VarOrder.T (4996%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5510 ?T4996.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5510 ?V5510 ?T4996 ?V4996.
Qed.
Lemma node_5501: same_field 5504%num ->same_field 5503%num ->same_field 5501%num.
Proof.
 move=> [T5504 V5504] [T5503 V5503].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5501%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5504%num)) (@Eref VarOrder.T (5503%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 88(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5501%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5504%num)) (@Eref VarOrder.T (5503%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5501%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5504%num)) (@Eref VarOrder.T (5503%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 88(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5501%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5504%num)) (@Eref VarOrder.T (5503%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5504 ?T5503.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5504 ?V5504 ?T5503 ?V5503.
Qed.
Lemma node_5499: same_field 5502%num ->same_field 5501%num ->same_field 5499%num.
Proof.
 move=> [T5502 V5502] [T5501 V5501].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5499%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5502%num)) (@Eref VarOrder.T (5501%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 89(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5499%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5502%num)) (@Eref VarOrder.T (5501%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5499%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5502%num)) (@Eref VarOrder.T (5501%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 89(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5499%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5502%num)) (@Eref VarOrder.T (5501%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5502 ?T5501.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5502 ?V5502 ?T5501 ?V5501.
Qed.
Lemma node_5450: same_field 5500%num ->same_field 5499%num ->same_field 5450%num.
Proof.
 move=> [T5500 V5500] [T5499 V5499].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5450%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5500%num)) (@Eref VarOrder.T (5499%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 90(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5450%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5500%num)) (@Eref VarOrder.T (5499%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5450%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5500%num)) (@Eref VarOrder.T (5499%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 90(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5450%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5500%num)) (@Eref VarOrder.T (5499%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5500 ?T5499.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5500 ?V5500 ?T5499 ?V5499.
Qed.
Lemma node_5448: same_field 5450%num ->same_field 5448%num.
Proof.
 move=> [T5450 V5450].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5448%num (@Eref VarOrder.T (5450%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 91(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5448%num (@Eref VarOrder.T (5450%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5448%num (@Eref VarOrder.T (5450%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 91(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5448%num (@Eref VarOrder.T (5450%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5450.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5450 ?V5450.
Qed.
Lemma node_5550: same_field 3614%num ->same_field 5550%num.
Proof.
 move=> [T3614 V3614].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5550%num (@Eref VarOrder.T (3614%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 92(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5550%num (@Eref VarOrder.T (3614%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5550%num (@Eref VarOrder.T (3614%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 92(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5550%num (@Eref VarOrder.T (3614%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3614.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3614 ?V3614.
Qed.
Lemma node_5549: same_field 5550%num ->same_field 5549%num.
Proof.
 move=> [T5550 V5550].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5549%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5550%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 93(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5549%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5550%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5549%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5550%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 93(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5549%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5550%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5550.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5550 ?V5550.
Qed.
Lemma node_5548: same_field 5549%num ->same_field 5548%num.
Proof.
 move=> [T5549 V5549].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5548%num (@Eref VarOrder.T (5549%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 94(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5548%num (@Eref VarOrder.T (5549%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5548%num (@Eref VarOrder.T (5549%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 94(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5548%num (@Eref VarOrder.T (5549%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5549.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5549 ?V5549.
Qed.
Lemma node_5547: same_field 5548%num ->same_field 5547%num.
Proof.
 move=> [T5548 V5548].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5547%num (@Eref VarOrder.T (5548%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 95(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5547%num (@Eref VarOrder.T (5548%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5547%num (@Eref VarOrder.T (5548%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 95(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5547%num (@Eref VarOrder.T (5548%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5548.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5548 ?V5548.
Qed.
Lemma node_5542: same_field 5547%num ->same_field 5542%num.
Proof.
 move=> [T5547 V5547].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5542%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5547%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 96(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5542%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5547%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5542%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5547%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 96(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5542%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5547%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5547.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5547 ?V5547.
Qed.
Lemma node_5541: same_field 5542%num ->same_field 5541%num.
Proof.
 move=> [T5542 V5542].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5541%num (@Eref VarOrder.T (5542%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 97(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5541%num (@Eref VarOrder.T (5542%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5541%num (@Eref VarOrder.T (5542%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 97(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5541%num (@Eref VarOrder.T (5542%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5542.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5542 ?V5542.
Qed.
Lemma node_5546: same_field 3614%num ->same_field 5546%num.
Proof.
 move=> [T3614 V3614].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5546%num (@Eref VarOrder.T (3614%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 98(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5546%num (@Eref VarOrder.T (3614%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5546%num (@Eref VarOrder.T (3614%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 98(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5546%num (@Eref VarOrder.T (3614%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3614.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3614 ?V3614.
Qed.
Lemma node_5545: same_field 5546%num ->same_field 5545%num.
Proof.
 move=> [T5546 V5546].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5545%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5546%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 99(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5545%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5546%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5545%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5546%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 99(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5545%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5546%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5546.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5546 ?V5546.
Qed.
Lemma node_5543: same_field 5545%num ->same_field 5543%num.
Proof.
 move=> [T5545 V5545].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5543%num (@Eref VarOrder.T (5545%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 100(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5543%num (@Eref VarOrder.T (5545%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5543%num (@Eref VarOrder.T (5545%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 100(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5543%num (@Eref VarOrder.T (5545%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5545.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5545 ?V5545.
Qed.
Lemma node_5540: same_field 5543%num ->same_field 4993%num ->same_field 5540%num.
Proof.
 move=> [T5543 V5543] [T4993 V4993].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5540%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5543%num)) (@Eref VarOrder.T (4993%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 101(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5540%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5543%num)) (@Eref VarOrder.T (4993%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5540%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5543%num)) (@Eref VarOrder.T (4993%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 101(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5540%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5543%num)) (@Eref VarOrder.T (4993%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5543 ?T4993.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5543 ?V5543 ?T4993 ?V4993.
Qed.
Lemma node_5524: same_field 5541%num ->same_field 5540%num ->same_field 5524%num.
Proof.
 move=> [T5541 V5541] [T5540 V5540].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5524%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5541%num)) (@Eref VarOrder.T (5540%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 102(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5524%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5541%num)) (@Eref VarOrder.T (5540%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5524%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5541%num)) (@Eref VarOrder.T (5540%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 102(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5524%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5541%num)) (@Eref VarOrder.T (5540%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5541 ?T5540.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5541 ?V5541 ?T5540 ?V5540.
Qed.
Lemma node_5539: same_field 3614%num ->same_field 5539%num.
Proof.
 move=> [T3614 V3614].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5539%num (@Eref VarOrder.T (3614%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 103(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5539%num (@Eref VarOrder.T (3614%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5539%num (@Eref VarOrder.T (3614%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 103(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5539%num (@Eref VarOrder.T (3614%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3614.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3614 ?V3614.
Qed.
Lemma node_5533: same_field 5539%num ->same_field 5533%num.
Proof.
 move=> [T5539 V5539].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5533%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5539%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 104(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5533%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5539%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5533%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5539%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 104(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5533%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5539%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5539.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5539 ?V5539.
Qed.
Lemma node_5529: same_field 5533%num ->same_field 5529%num.
Proof.
 move=> [T5533 V5533].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5529%num (@Eref VarOrder.T (5533%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 105(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5529%num (@Eref VarOrder.T (5533%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5529%num (@Eref VarOrder.T (5533%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 105(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5529%num (@Eref VarOrder.T (5533%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5533.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5533 ?V5533.
Qed.
Lemma node_5531: same_field 5529%num ->same_field 5531%num.
Proof.
 move=> [T5529 V5529].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5531%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5529%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 106(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5531%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5529%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5531%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5529%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 106(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5531%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5529%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5529.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5529 ?V5529.
Qed.
Lemma node_5538: same_field 3614%num ->same_field 5538%num.
Proof.
 move=> [T3614 V3614].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5538%num (@Eref VarOrder.T (3614%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 107(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5538%num (@Eref VarOrder.T (3614%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5538%num (@Eref VarOrder.T (3614%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 107(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5538%num (@Eref VarOrder.T (3614%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3614.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3614 ?V3614.
Qed.
Lemma node_5532: same_field 5538%num ->same_field 5532%num.
Proof.
 move=> [T5538 V5538].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5532%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5538%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 108(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5532%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5538%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5532%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5538%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 108(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5532%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5538%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5538.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5538 ?V5538.
Qed.
Lemma node_5530: same_field 5532%num ->same_field 5530%num.
Proof.
 move=> [T5532 V5532].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5530%num (@Eref VarOrder.T (5532%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 109(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5530%num (@Eref VarOrder.T (5532%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5530%num (@Eref VarOrder.T (5532%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 109(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5530%num (@Eref VarOrder.T (5532%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5532.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5532 ?V5532.
Qed.
Lemma node_5526: same_field 5531%num ->same_field 5530%num ->same_field 5526%num.
Proof.
 move=> [T5531 V5531] [T5530 V5530].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5526%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5531%num)) (@Eref VarOrder.T (5530%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 110(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5526%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5531%num)) (@Eref VarOrder.T (5530%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5526%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5531%num)) (@Eref VarOrder.T (5530%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 110(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5526%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5531%num)) (@Eref VarOrder.T (5530%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5531 ?T5530.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5531 ?V5531 ?T5530 ?V5530.
Qed.
Lemma node_5528: same_field 5529%num ->same_field 5528%num.
Proof.
 move=> [T5529 V5529].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5528%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5529%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 111(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5528%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5529%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5528%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5529%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 111(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5528%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5529%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5529.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5529 ?V5529.
Qed.
Lemma node_5534: same_field 4999%num ->same_field 4998%num ->same_field 5534%num.
Proof.
 move=> [T4999 V4999] [T4998 V4998].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5534%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 112(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5534%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5534%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 112(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5534%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4999 ?T4998.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4999 ?V4999 ?T4998 ?V4998.
Qed.
Lemma node_5527: same_field 5534%num ->same_field 4996%num ->same_field 5527%num.
Proof.
 move=> [T5534 V5534] [T4996 V4996].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5527%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5534%num)) (@Eref VarOrder.T (4996%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 113(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5527%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5534%num)) (@Eref VarOrder.T (4996%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5527%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5534%num)) (@Eref VarOrder.T (4996%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 113(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5527%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5534%num)) (@Eref VarOrder.T (4996%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5534 ?T4996.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5534 ?V5534 ?T4996 ?V4996.
Qed.
Lemma node_5525: same_field 5528%num ->same_field 5527%num ->same_field 5525%num.
Proof.
 move=> [T5528 V5528] [T5527 V5527].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5525%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5528%num)) (@Eref VarOrder.T (5527%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 114(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5525%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5528%num)) (@Eref VarOrder.T (5527%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5525%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5528%num)) (@Eref VarOrder.T (5527%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 114(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5525%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5528%num)) (@Eref VarOrder.T (5527%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5528 ?T5527.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5528 ?V5528 ?T5527 ?V5527.
Qed.
Lemma node_5523: same_field 5526%num ->same_field 5525%num ->same_field 5523%num.
Proof.
 move=> [T5526 V5526] [T5525 V5525].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5523%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5526%num)) (@Eref VarOrder.T (5525%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 115(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5523%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5526%num)) (@Eref VarOrder.T (5525%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5523%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5526%num)) (@Eref VarOrder.T (5525%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 115(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5523%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5526%num)) (@Eref VarOrder.T (5525%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5526 ?T5525.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5526 ?V5526 ?T5525 ?V5525.
Qed.
Lemma node_5449: same_field 5524%num ->same_field 5523%num ->same_field 5449%num.
Proof.
 move=> [T5524 V5524] [T5523 V5523].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5449%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5524%num)) (@Eref VarOrder.T (5523%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 116(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5449%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5524%num)) (@Eref VarOrder.T (5523%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5449%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5524%num)) (@Eref VarOrder.T (5523%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 116(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5449%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5524%num)) (@Eref VarOrder.T (5523%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5524 ?T5523.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5524 ?V5524 ?T5523 ?V5523.
Qed.
Lemma node_5447: same_field 5449%num ->same_field 5447%num.
Proof.
 move=> [T5449 V5449].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5447%num (@Eref VarOrder.T (5449%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 117(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5447%num (@Eref VarOrder.T (5449%num)) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5447%num (@Eref VarOrder.T (5449%num))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 117(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5447%num (@Eref VarOrder.T (5449%num)) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5449.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5449 ?V5449.
Qed.
Lemma node_5441: same_field 5448%num ->same_field 5447%num ->same_field 5441%num.
Proof.
 move=> [T5448 V5448] [T5447 V5447].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5441%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5448%num)) (@Eref VarOrder.T (5447%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 118(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5441%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5448%num)) (@Eref VarOrder.T (5447%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5441%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5448%num)) (@Eref VarOrder.T (5447%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 118(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5441%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5448%num)) (@Eref VarOrder.T (5447%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5448 ?T5447.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5448 ?V5448 ?T5447 ?V5447.
Qed.
Lemma node_5425: same_field 5442%num ->same_field 5441%num ->same_field 5425%num.
Proof.
 move=> [T5442 V5442] [T5441 V5441].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5425%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5442%num)) (@Eref VarOrder.T (5441%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 119(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5425%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5442%num)) (@Eref VarOrder.T (5441%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5425%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5442%num)) (@Eref VarOrder.T (5441%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 119(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5425%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5442%num)) (@Eref VarOrder.T (5441%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5442 ?T5441.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5442 ?V5442 ?T5441 ?V5441.
Qed.
Lemma node_5440: same_field 5425%num ->same_field 5440%num.
Proof.
 move=> [T5425 V5425].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5440%num (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T (5425%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 120(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5440%num (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T (5425%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5440%num (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T (5425%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 120(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5440%num (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T (5425%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5425.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5425 ?V5425.
Qed.
Lemma node_4936: same_field 3622%num ->same_field 5440%num ->same_field 4936%num.
Proof.
 move=> [T3622 V3622] [T5440 V5440].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 4936%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3622%num)) (@Eref VarOrder.T (5440%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 121(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)4936%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3622%num)) (@Eref VarOrder.T (5440%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 4936%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3622%num)) (@Eref VarOrder.T (5440%num)))(DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.statement_by_index 121(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)4936%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3622%num)) (@Eref VarOrder.T (5440%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3622 ?T5440.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3622 ?V3622 ?T5440 ?V5440.
Qed.
Theorem hit_vector_same_fields : Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 3603%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3603%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 3621%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3621%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 3611%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3611%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 3612%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3612%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 3613%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3613%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 3614%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3614%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->same_field 5425%num.
Proof.
 move=> V3622 V3603 V3621 V3611 V3612 V3613 V3614.
 have H3622:same_field 3622%num.
 { split;last exact V3622.
   have T0:TE.vtyp 3622%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types left)=Fuint 1.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   have T1:TE.vtyp 3622%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types right)=Fuint 1.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   by rewrite T0 T1. }
 have H3603:same_field 3603%num.
 { split;last exact V3603.
   have T0:TE.vtyp 3603%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types left)=Fuint 64.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   have T1:TE.vtyp 3603%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types right)=Fuint 64.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   by rewrite T0 T1. }
 have H3621:same_field 3621%num.
 { split;last exact V3621.
   have T0:TE.vtyp 3621%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types left)=Fuint 39.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   have T1:TE.vtyp 3621%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types right)=Fuint 39.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   by rewrite T0 T1. }
 have H3611:same_field 3611%num.
 { split;last exact V3611.
   have T0:TE.vtyp 3611%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types left)=Fuint 121.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   have T1:TE.vtyp 3611%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types right)=Fuint 121.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   by rewrite T0 T1. }
 have H3612:same_field 3612%num.
 { split;last exact V3612.
   have T0:TE.vtyp 3612%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types left)=Fuint 121.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   have T1:TE.vtyp 3612%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types right)=Fuint 121.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   by rewrite T0 T1. }
 have H3613:same_field 3613%num.
 { split;last exact V3613.
   have T0:TE.vtyp 3613%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types left)=Fuint 121.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   have T1:TE.vtyp 3613%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types right)=Fuint 121.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   by rewrite T0 T1. }
 have H3614:same_field 3614%num.
 { split;last exact V3614.
   have T0:TE.vtyp 3614%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types left)=Fuint 121.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   have T1:TE.vtyp 3614%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types right)=Fuint 121.
   { apply DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wire_type;cbn[DUTMemoryRequestPipelineHitBindings.DUTMemoryRequestPipelineHitBindings.wires List.In];tauto. }
   by rewrite T0 T1. }
 have H5474:=node_5474 H3611.
 have H5473:=node_5473 H5474.
 have H5472:=node_5472 H5473.
 have H5471:=node_5471 H5472.
 have H5467:=node_5467 H5471.
 have H5466:=node_5466 H5467.
 have H5470:=node_5470 H3611.
 have H5469:=node_5469 H5470.
 have H5468:=node_5468 H5469.
 have H5551:=node_5551 H3603.
 have H5544:=node_5544 H5551.
 have H4993:=node_4993 H5544.
 have H5465:=node_5465 H5468 H4993.
 have H5452:=node_5452 H5466 H5465.
 have H5464:=node_5464 H3611.
 have H5461:=node_5461 H5464.
 have H5457:=node_5457 H5461.
 have H5459:=node_5459 H5457.
 have H5463:=node_5463 H3611.
 have H5460:=node_5460 H5463.
 have H5458:=node_5458 H5460.
 have H5454:=node_5454 H5459 H5458.
 have H5456:=node_5456 H5457.
 have H5555:=node_5555 H3621.
 have H5554:=node_5554 H5555.
 have H5553:=node_5553 H5554.
 have H5552:=node_5552 H5553.
 have H5537:=node_5537 H5552.
 have H4999:=node_4999 H5537.
 have H5536:=node_5536 H5552.
 have H4998:=node_4998 H5536.
 have H5462:=node_5462 H4999 H4998.
 have H5535:=node_5535 H5552.
 have H4996:=node_4996 H5535.
 have H5455:=node_5455 H5462 H4996.
 have H5453:=node_5453 H5456 H5455.
 have H5451:=node_5451 H5454 H5453.
 have H5446:=node_5446 H5452 H5451.
 have H5444:=node_5444 H5446.
 have H5498:=node_5498 H3612.
 have H5497:=node_5497 H5498.
 have H5496:=node_5496 H5497.
 have H5495:=node_5495 H5496.
 have H5491:=node_5491 H5495.
 have H5490:=node_5490 H5491.
 have H5494:=node_5494 H3612.
 have H5493:=node_5493 H5494.
 have H5492:=node_5492 H5493.
 have H5489:=node_5489 H5492 H4993.
 have H5476:=node_5476 H5490 H5489.
 have H5488:=node_5488 H3612.
 have H5485:=node_5485 H5488.
 have H5481:=node_5481 H5485.
 have H5483:=node_5483 H5481.
 have H5487:=node_5487 H3612.
 have H5484:=node_5484 H5487.
 have H5482:=node_5482 H5484.
 have H5478:=node_5478 H5483 H5482.
 have H5480:=node_5480 H5481.
 have H5486:=node_5486 H4999 H4998.
 have H5479:=node_5479 H5486 H4996.
 have H5477:=node_5477 H5480 H5479.
 have H5475:=node_5475 H5478 H5477.
 have H5445:=node_5445 H5476 H5475.
 have H5443:=node_5443 H5445.
 have H5442:=node_5442 H5444 H5443.
 have H5522:=node_5522 H3613.
 have H5521:=node_5521 H5522.
 have H5520:=node_5520 H5521.
 have H5519:=node_5519 H5520.
 have H5515:=node_5515 H5519.
 have H5514:=node_5514 H5515.
 have H5518:=node_5518 H3613.
 have H5517:=node_5517 H5518.
 have H5516:=node_5516 H5517.
 have H5513:=node_5513 H5516 H4993.
 have H5500:=node_5500 H5514 H5513.
 have H5512:=node_5512 H3613.
 have H5509:=node_5509 H5512.
 have H5505:=node_5505 H5509.
 have H5507:=node_5507 H5505.
 have H5511:=node_5511 H3613.
 have H5508:=node_5508 H5511.
 have H5506:=node_5506 H5508.
 have H5502:=node_5502 H5507 H5506.
 have H5504:=node_5504 H5505.
 have H5510:=node_5510 H4999 H4998.
 have H5503:=node_5503 H5510 H4996.
 have H5501:=node_5501 H5504 H5503.
 have H5499:=node_5499 H5502 H5501.
 have H5450:=node_5450 H5500 H5499.
 have H5448:=node_5448 H5450.
 have H5550:=node_5550 H3614.
 have H5549:=node_5549 H5550.
 have H5548:=node_5548 H5549.
 have H5547:=node_5547 H5548.
 have H5542:=node_5542 H5547.
 have H5541:=node_5541 H5542.
 have H5546:=node_5546 H3614.
 have H5545:=node_5545 H5546.
 have H5543:=node_5543 H5545.
 have H5540:=node_5540 H5543 H4993.
 have H5524:=node_5524 H5541 H5540.
 have H5539:=node_5539 H3614.
 have H5533:=node_5533 H5539.
 have H5529:=node_5529 H5533.
 have H5531:=node_5531 H5529.
 have H5538:=node_5538 H3614.
 have H5532:=node_5532 H5538.
 have H5530:=node_5530 H5532.
 have H5526:=node_5526 H5531 H5530.
 have H5528:=node_5528 H5529.
 have H5534:=node_5534 H4999 H4998.
 have H5527:=node_5527 H5534 H4996.
 have H5525:=node_5525 H5528 H5527.
 have H5523:=node_5523 H5526 H5525.
 have H5449:=node_5449 H5524 H5523.
 have H5447:=node_5447 H5449.
 have H5441:=node_5441 H5448 H5447.
 have H5425:=node_5425 H5442 H5441.
 have H5440:=node_5440 H5425.
 have H4936:=node_4936 H3622 H5440.
 exact H5425.
Qed.
Theorem hit_vector_same_snapshot : Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 3603%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3603%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 3621%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3621%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 3611%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3611%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 3612%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3612%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 3613%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3613%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 3614%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 3614%num(ActualRegisterLane.ActualRegisterLane.lane_store right) ->Store.acc 5425%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc 5425%num(ActualRegisterLane.ActualRegisterLane.lane_store right).
Proof.
 move=>V3622 V3603 V3621 V3611 V3612 V3613 V3614.
 exact(proj2(hit_vector_same_fields V3622 V3603 V3621 V3611 V3612 V3613 V3614)).
Qed.
End Views.
Print Assumptions hit_vector_same_fields.
Print Assumptions hit_vector_same_snapshot.
End DUTMemoryQueryHitVector.
