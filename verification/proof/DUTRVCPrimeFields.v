From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTRVCPrimeActual DUTRawRegisterIndex.
Module DUTRVCPrimeFields.
Lemma field_50293 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (50293%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4
 (8+to_nat (LoCircuit.LoCircuit.fit (Fuint 3) (extract 9 7 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))))).
Proof.
 have Value:=DUTRVCPrimeActual.DUTRVCPrimeActual.actual_prime view 0 (erefl true).
 have Equation:=DUTRVCPrimeLookup.DUTRVCPrimeLookup.node_equation view (50412%num) (@Eprim_unop VarOrder.T (Uextr 9 7) (@Eref VarOrder.T (48390%num))) ltac:(unfold DUTRVCPrimeLookup.DUTRVCPrimeLookup.all_nodes; do 0 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50412%num) (48390%num) 9 7 Equation.
 change (Store.acc (50293%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 (8+to_nat (Store.acc (50412%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Value.
 rewrite Value Leaf (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 9 7 (erefl true)). reflexivity.
Qed.
Print Assumptions field_50293.
Lemma field_50291 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (50291%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4
 (8+to_nat (LoCircuit.LoCircuit.fit (Fuint 3) (extract 4 2 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))))).
Proof.
 have Value:=DUTRVCPrimeActual.DUTRVCPrimeActual.actual_prime view 1 (erefl true).
 have Equation:=DUTRVCPrimeLookup.DUTRVCPrimeLookup.node_equation view (50389%num) (@Eprim_unop VarOrder.T (Uextr 4 2) (@Eref VarOrder.T (48390%num))) ltac:(unfold DUTRVCPrimeLookup.DUTRVCPrimeLookup.all_nodes; do 1 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50389%num) (48390%num) 4 2 Equation.
 change (Store.acc (50291%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 (8+to_nat (Store.acc (50389%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Value.
 rewrite Value Leaf (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 4 2 (erefl true)). reflexivity.
Qed.
Print Assumptions field_50291.
Lemma field_48908 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48908%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4
 (8+to_nat (LoCircuit.LoCircuit.fit (Fuint 3) (extract 9 7 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))))).
Proof.
 have Value:=DUTRVCPrimeActual.DUTRVCPrimeActual.actual_prime view 2 (erefl true).
 have Equation:=DUTRVCPrimeLookup.DUTRVCPrimeLookup.node_equation view (49027%num) (@Eprim_unop VarOrder.T (Uextr 9 7) (@Eref VarOrder.T (48345%num))) ltac:(unfold DUTRVCPrimeLookup.DUTRVCPrimeLookup.all_nodes; do 2 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (49027%num) (48345%num) 9 7 Equation.
 change (Store.acc (48908%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 (8+to_nat (Store.acc (49027%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Value.
 rewrite Value Leaf (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 9 7 (erefl true)). reflexivity.
Qed.
Print Assumptions field_48908.
Lemma field_48906 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48906%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4
 (8+to_nat (LoCircuit.LoCircuit.fit (Fuint 3) (extract 4 2 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))))).
Proof.
 have Value:=DUTRVCPrimeActual.DUTRVCPrimeActual.actual_prime view 3 (erefl true).
 have Equation:=DUTRVCPrimeLookup.DUTRVCPrimeLookup.node_equation view (49004%num) (@Eprim_unop VarOrder.T (Uextr 4 2) (@Eref VarOrder.T (48345%num))) ltac:(unfold DUTRVCPrimeLookup.DUTRVCPrimeLookup.all_nodes; do 3 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (49004%num) (48345%num) 4 2 Equation.
 change (Store.acc (48906%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 (8+to_nat (Store.acc (49004%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Value.
 rewrite Value Leaf (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 4 2 (erefl true)). reflexivity.
Qed.
Print Assumptions field_48906.
End DUTRVCPrimeFields.
