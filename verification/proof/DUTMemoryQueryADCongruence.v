From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryQueryADBindings ActualRegisterLane ParameterizedRFTransitionCone MemoryQueueControlStep.
Module DUTMemoryQueryADCongruence.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Views.
Context{choices phase0 previous0 inputs0 states0 phase1 previous1 inputs1 states1}
 (left:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase0 previous0 inputs0 states0)
 (right:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase1 previous1 inputs1 states1).
Definition same_field n := TE.vtyp n(ActualFlatEdgeView.ActualFlatEdgeView.view_types left)=TE.vtyp n(ActualFlatEdgeView.ActualFlatEdgeView.view_types right) /\ Store.acc n(ActualRegisterLane.ActualRegisterLane.lane_store left)=Store.acc n(ActualRegisterLane.ActualRegisterLane.lane_store right).
Lemma node_5423: same_field 4260%num ->same_field 5423%num.
Proof.
 move=> [T4260 V4260].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5423%num ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (4260%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 0(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5423%num ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (4260%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5423%num ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (4260%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 0(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5423%num ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (4260%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4260.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4260 ?V4260.
Qed.
Lemma node_5419: same_field 5423%num ->same_field 3614%num ->same_field 5419%num.
Proof.
 move=> [T5423 V5423] [T3614 V3614].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5419%num ((@Emux VarOrder.T (@Eref VarOrder.T (5423%num)) (@Eref VarOrder.T (3614%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 1(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5419%num ((@Emux VarOrder.T (@Eref VarOrder.T (5423%num)) (@Eref VarOrder.T (3614%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5419%num ((@Emux VarOrder.T (@Eref VarOrder.T (5423%num)) (@Eref VarOrder.T (3614%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 1(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5419%num ((@Emux VarOrder.T (@Eref VarOrder.T (5423%num)) (@Eref VarOrder.T (3614%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5423 ?T3614.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5423 ?V5423 ?T3614 ?V3614.
Qed.
Lemma node_5422: same_field 4260%num ->same_field 5422%num.
Proof.
 move=> [T4260 V4260].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5422%num ((@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (4260%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 2(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5422%num ((@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (4260%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5422%num ((@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (4260%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 2(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5422%num ((@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (4260%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4260.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4260 ?V4260.
Qed.
Lemma node_5418: same_field 5422%num ->same_field 3613%num ->same_field 5418%num.
Proof.
 move=> [T5422 V5422] [T3613 V3613].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5418%num ((@Emux VarOrder.T (@Eref VarOrder.T (5422%num)) (@Eref VarOrder.T (3613%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 3(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5418%num ((@Emux VarOrder.T (@Eref VarOrder.T (5422%num)) (@Eref VarOrder.T (3613%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5418%num ((@Emux VarOrder.T (@Eref VarOrder.T (5422%num)) (@Eref VarOrder.T (3613%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 3(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5418%num ((@Emux VarOrder.T (@Eref VarOrder.T (5422%num)) (@Eref VarOrder.T (3613%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5422 ?T3613.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5422 ?V5422 ?T3613 ?V3613.
Qed.
Lemma node_5417: same_field 5419%num ->same_field 5418%num ->same_field 5417%num.
Proof.
 move=> [T5419 V5419] [T5418 V5418].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5417%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5419%num)) (@Eref VarOrder.T (5418%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 4(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5417%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5419%num)) (@Eref VarOrder.T (5418%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5417%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5419%num)) (@Eref VarOrder.T (5418%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 4(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5417%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5419%num)) (@Eref VarOrder.T (5418%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5419 ?T5418.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5419 ?V5419 ?T5418 ?V5418.
Qed.
Lemma node_5421: same_field 4260%num ->same_field 5421%num.
Proof.
 move=> [T4260 V4260].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5421%num ((@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (4260%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 5(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5421%num ((@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (4260%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5421%num ((@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (4260%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 5(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5421%num ((@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (4260%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4260.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4260 ?V4260.
Qed.
Lemma node_5416: same_field 5421%num ->same_field 3612%num ->same_field 5416%num.
Proof.
 move=> [T5421 V5421] [T3612 V3612].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5416%num ((@Emux VarOrder.T (@Eref VarOrder.T (5421%num)) (@Eref VarOrder.T (3612%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 6(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5416%num ((@Emux VarOrder.T (@Eref VarOrder.T (5421%num)) (@Eref VarOrder.T (3612%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5416%num ((@Emux VarOrder.T (@Eref VarOrder.T (5421%num)) (@Eref VarOrder.T (3612%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 6(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5416%num ((@Emux VarOrder.T (@Eref VarOrder.T (5421%num)) (@Eref VarOrder.T (3612%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5421 ?T3612.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5421 ?V5421 ?T3612 ?V3612.
Qed.
Lemma node_5415: same_field 5417%num ->same_field 5416%num ->same_field 5415%num.
Proof.
 move=> [T5417 V5417] [T5416 V5416].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5415%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5417%num)) (@Eref VarOrder.T (5416%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 7(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5415%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5417%num)) (@Eref VarOrder.T (5416%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5415%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5417%num)) (@Eref VarOrder.T (5416%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 7(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5415%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5417%num)) (@Eref VarOrder.T (5416%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5417 ?T5416.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5417 ?V5417 ?T5416 ?V5416.
Qed.
Lemma node_5420: same_field 4260%num ->same_field 5420%num.
Proof.
 move=> [T4260 V4260].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5420%num ((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (4260%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 8(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5420%num ((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (4260%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5420%num ((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (4260%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 8(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5420%num ((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (4260%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4260.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4260 ?V4260.
Qed.
Lemma node_5414: same_field 5420%num ->same_field 3611%num ->same_field 5414%num.
Proof.
 move=> [T5420 V5420] [T3611 V3611].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5414%num ((@Emux VarOrder.T (@Eref VarOrder.T (5420%num)) (@Eref VarOrder.T (3611%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 9(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5414%num ((@Emux VarOrder.T (@Eref VarOrder.T (5420%num)) (@Eref VarOrder.T (3611%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5414%num ((@Emux VarOrder.T (@Eref VarOrder.T (5420%num)) (@Eref VarOrder.T (3611%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 9(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5414%num ((@Emux VarOrder.T (@Eref VarOrder.T (5420%num)) (@Eref VarOrder.T (3611%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5420 ?T3611.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5420 ?V5420 ?T3611 ?V3611.
Qed.
Lemma node_5413: same_field 5415%num ->same_field 5414%num ->same_field 5413%num.
Proof.
 move=> [T5415 V5415] [T5414 V5414].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5413%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5415%num)) (@Eref VarOrder.T (5414%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 10(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5413%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5415%num)) (@Eref VarOrder.T (5414%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5413%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5415%num)) (@Eref VarOrder.T (5414%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 10(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5413%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5415%num)) (@Eref VarOrder.T (5414%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5415 ?T5414.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5415 ?V5415 ?T5414 ?V5414.
Qed.
Lemma node_5412: same_field 5413%num ->same_field 5412%num.
Proof.
 move=> [T5413 V5413].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5412%num ((@Eref VarOrder.T (5413%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 11(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5412%num ((@Eref VarOrder.T (5413%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5412%num ((@Eref VarOrder.T (5413%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 11(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5412%num ((@Eref VarOrder.T (5413%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5413.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5413 ?V5413.
Qed.
Lemma node_5411: same_field 5412%num ->same_field 5411%num.
Proof.
 move=> [T5412 V5412].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5411%num ((@Eref VarOrder.T (5412%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 12(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5411%num ((@Eref VarOrder.T (5412%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5411%num ((@Eref VarOrder.T (5412%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 12(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5411%num ((@Eref VarOrder.T (5412%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5412.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5412 ?V5412.
Qed.
Lemma node_5410: same_field 5411%num ->same_field 5410%num.
Proof.
 move=> [T5411 V5411].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5410%num ((@Eprim_unop VarOrder.T (Uextr 120 52) (@Eref VarOrder.T (5411%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 13(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5410%num ((@Eprim_unop VarOrder.T (Uextr 120 52) (@Eref VarOrder.T (5411%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5410%num ((@Eprim_unop VarOrder.T (Uextr 120 52) (@Eref VarOrder.T (5411%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 13(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5410%num ((@Eprim_unop VarOrder.T (Uextr 120 52) (@Eref VarOrder.T (5411%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5411.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5411 ?V5411.
Qed.
Lemma node_5409: same_field 5410%num ->same_field 5409%num.
Proof.
 move=> [T5410 V5410].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5409%num ((@Eref VarOrder.T (5410%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 14(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5409%num ((@Eref VarOrder.T (5410%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5409%num ((@Eref VarOrder.T (5410%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 14(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5409%num ((@Eref VarOrder.T (5410%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5410.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5410 ?V5410.
Qed.
Lemma node_5408: same_field 5409%num ->same_field 5408%num.
Proof.
 move=> [T5409 V5409].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5408%num ((@Eref VarOrder.T (5409%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 15(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5408%num ((@Eref VarOrder.T (5409%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5408%num ((@Eref VarOrder.T (5409%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 15(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5408%num ((@Eref VarOrder.T (5409%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5409.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5409 ?V5409.
Qed.
Lemma node_5391: same_field 5408%num ->same_field 5391%num.
Proof.
 move=> [T5408 V5408].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5391%num ((@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (5408%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 16(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5391%num ((@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (5408%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5391%num ((@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (5408%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 16(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5391%num ((@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (5408%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5408.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5408 ?V5408.
Qed.
Lemma node_5390: same_field 5391%num ->same_field 5390%num.
Proof.
 move=> [T5391 V5391].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5390%num ((@Eref VarOrder.T (5391%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 17(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5390%num ((@Eref VarOrder.T (5391%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5390%num ((@Eref VarOrder.T (5391%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 17(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5390%num ((@Eref VarOrder.T (5391%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5391.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5391 ?V5391.
Qed.
Lemma node_5389: same_field 5390%num ->same_field 5389%num.
Proof.
 move=> [T5390 V5390].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5389%num ((@Eref VarOrder.T (5390%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 18(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5389%num ((@Eref VarOrder.T (5390%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5389%num ((@Eref VarOrder.T (5390%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 18(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5389%num ((@Eref VarOrder.T (5390%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5390.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5390 ?V5390.
Qed.
Lemma node_5388: same_field 5389%num ->same_field 5388%num.
Proof.
 move=> [T5389 V5389].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5388%num ((@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (5389%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 19(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5388%num ((@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (5389%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5388%num ((@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (5389%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 19(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5388%num ((@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (5389%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5389.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5389 ?V5389.
Qed.
Lemma node_4909: same_field 5388%num ->same_field 4909%num.
Proof.
 move=> [T5388 V5388].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 4909%num ((@Eref VarOrder.T (5388%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 20(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)4909%num ((@Eref VarOrder.T (5388%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 4909%num ((@Eref VarOrder.T (5388%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 20(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)4909%num ((@Eref VarOrder.T (5388%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5388.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5388 ?V5388.
Qed.
Lemma node_5384: same_field 4909%num ->same_field 5384%num.
Proof.
 move=> [T4909 V4909].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5384%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4909%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 21(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5384%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4909%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5384%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4909%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 21(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5384%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4909%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4909.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4909 ?V4909.
Qed.
Lemma node_5387: same_field 5389%num ->same_field 5387%num.
Proof.
 move=> [T5389 V5389].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5387%num ((@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (5389%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 22(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5387%num ((@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (5389%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5387%num ((@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (5389%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 22(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5387%num ((@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (5389%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5389.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5389 ?V5389.
Qed.
Lemma node_4910: same_field 5387%num ->same_field 4910%num.
Proof.
 move=> [T5387 V5387].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 4910%num ((@Eref VarOrder.T (5387%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 23(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)4910%num ((@Eref VarOrder.T (5387%num))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 4910%num ((@Eref VarOrder.T (5387%num)))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 23(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)4910%num ((@Eref VarOrder.T (5387%num))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5387.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5387 ?V5387.
Qed.
Lemma node_5386: same_field 4910%num ->same_field 5386%num.
Proof.
 move=> [T4910 V4910].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5386%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4910%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 24(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5386%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4910%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5386%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4910%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 24(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5386%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4910%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4910.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T4910 ?V4910.
Qed.
Lemma node_5385: same_field 3619%num ->same_field 5385%num.
Proof.
 move=> [T3619 V3619].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5385%num ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 25(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5385%num ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5385%num ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 25(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5385%num ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3619.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T3619 ?V3619.
Qed.
Lemma node_5383: same_field 5386%num ->same_field 5385%num ->same_field 5383%num.
Proof.
 move=> [T5386 V5386] [T5385 V5385].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5383%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5386%num)) (@Eref VarOrder.T (5385%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 26(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5383%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5386%num)) (@Eref VarOrder.T (5385%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5383%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5386%num)) (@Eref VarOrder.T (5385%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 26(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5383%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5386%num)) (@Eref VarOrder.T (5385%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5386 ?T5385.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5386 ?V5386 ?T5385 ?V5385.
Qed.
Lemma node_5382: same_field 5384%num ->same_field 5383%num ->same_field 5382%num.
Proof.
 move=> [T5384 V5384] [T5383 V5383].
 have Node0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 5382%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5384%num)) (@Eref VarOrder.T (5383%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 27(erefl true)).
 have[Type0 Value0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)5382%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5384%num)) (@Eref VarOrder.T (5383%num)))) Node0(erefl true).
 have Node1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 5382%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5384%num)) (@Eref VarOrder.T (5383%num))))(DUTMemoryQueryADBindings.DUTMemoryQueryADBindings.statement_by_index 27(erefl true)).
 have[Type1 Value1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)5382%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5384%num)) (@Eref VarOrder.T (5383%num)))) Node1(erefl true).
 split.
 - rewrite Type0 Type1. cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5384 ?T5383.
 - rewrite Value0 Value1 ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   by rewrite ?T5384 ?V5384 ?T5383 ?V5383.
Qed.
Theorem selected_metadata_ad : same_field 4260%num ->same_field 3611%num ->same_field 3612%num ->same_field 3613%num ->same_field 3614%num ->same_field 3619%num ->same_field 5382%num.
Proof.
 move=> H4260 H3611 H3612 H3613 H3614 H3619.
 have H5423:=node_5423 H4260.
 have H5419:=node_5419 H5423 H3614.
 have H5422:=node_5422 H4260.
 have H5418:=node_5418 H5422 H3613.
 have H5417:=node_5417 H5419 H5418.
 have H5421:=node_5421 H4260.
 have H5416:=node_5416 H5421 H3612.
 have H5415:=node_5415 H5417 H5416.
 have H5420:=node_5420 H4260.
 have H5414:=node_5414 H5420 H3611.
 have H5413:=node_5413 H5415 H5414.
 have H5412:=node_5412 H5413.
 have H5411:=node_5411 H5412.
 have H5410:=node_5410 H5411.
 have H5409:=node_5409 H5410.
 have H5408:=node_5408 H5409.
 have H5391:=node_5391 H5408.
 have H5390:=node_5390 H5391.
 have H5389:=node_5389 H5390.
 have H5388:=node_5388 H5389.
 have H4909:=node_4909 H5388.
 have H5384:=node_5384 H4909.
 have H5387:=node_5387 H5389.
 have H4910:=node_4910 H5387.
 have H5386:=node_5386 H4910.
 have H5385:=node_5385 H3619.
 have H5383:=node_5383 H5386 H5385.
 have H5382:=node_5382 H5384 H5383.
 exact H5382.
Qed.
End Views.
Print Assumptions selected_metadata_ad.
End DUTMemoryQueryADCongruence.
