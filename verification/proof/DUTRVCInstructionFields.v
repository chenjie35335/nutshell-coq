From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTDecoderFieldViews DUTRawRegisterIndex.
Module DUTRVCInstructionFields.
Lemma field_50268 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (50268%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 19 15 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (50268%num) (@Eprim_unop VarOrder.T (Uextr 19 15) (@Eref VarOrder.T (48390%num)))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes; do 518 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50268%num) (48390%num) 19 15 Equation.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 19 15 (erefl true)).
 exact Leaf.
Qed.
Print Assumptions field_50268.
Lemma field_50265 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (50265%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 24 20 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (50265%num) (@Eprim_unop VarOrder.T (Uextr 24 20) (@Eref VarOrder.T (48390%num)))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes; do 519 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50265%num) (48390%num) 24 20 Equation.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 24 20 (erefl true)).
 exact Leaf.
Qed.
Print Assumptions field_50265.
Lemma field_50262 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (50262%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 11 7 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (50262%num) (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (48390%num)))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes; do 520 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50262%num) (48390%num) 11 7 Equation.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 7 (erefl true)).
 exact Leaf.
Qed.
Print Assumptions field_50262.
Lemma field_50297 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (50297%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 11 7 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (50297%num) (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (48390%num)))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes; do 521 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50297%num) (48390%num) 11 7 Equation.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 7 (erefl true)).
 exact Leaf.
Qed.
Print Assumptions field_50297.
Lemma field_50295 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (50295%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 6 2 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (50295%num) (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (48390%num)))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes; do 522 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50295%num) (48390%num) 6 2 Equation.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 2 (erefl true)).
 exact Leaf.
Qed.
Print Assumptions field_50295.
Lemma field_48883 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48883%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 19 15 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (48883%num) (@Eprim_unop VarOrder.T (Uextr 19 15) (@Eref VarOrder.T (48345%num)))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes; do 523 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48883%num) (48345%num) 19 15 Equation.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 19 15 (erefl true)).
 exact Leaf.
Qed.
Print Assumptions field_48883.
Lemma field_48880 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48880%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 24 20 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (48880%num) (@Eprim_unop VarOrder.T (Uextr 24 20) (@Eref VarOrder.T (48345%num)))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes; do 524 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48880%num) (48345%num) 24 20 Equation.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 24 20 (erefl true)).
 exact Leaf.
Qed.
Print Assumptions field_48880.
Lemma field_48877 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48877%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 11 7 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (48877%num) (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (48345%num)))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes; do 525 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48877%num) (48345%num) 11 7 Equation.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 7 (erefl true)).
 exact Leaf.
Qed.
Print Assumptions field_48877.
Lemma field_48912 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48912%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 11 7 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (48912%num) (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (48345%num)))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes; do 526 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48912%num) (48345%num) 11 7 Equation.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 7 (erefl true)).
 exact Leaf.
Qed.
Print Assumptions field_48912.
Lemma field_48910 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48910%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 6 2 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (48910%num) (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (48345%num)))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes; do 527 right; left; reflexivity).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48910%num) (48345%num) 6 2 Equation.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 2 (erefl true)).
 exact Leaf.
Qed.
Print Assumptions field_48910.
End DUTRVCInstructionFields.
