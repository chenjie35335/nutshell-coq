From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import DUTRawRegisterIndexBindings DUTRawRegisterIndexSemantics.
Module DUTRawRegisterIndex.
Lemma node_equation {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id body :
 List.In (@Snode VarOrder.T id body) DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes -> LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) id body.
Proof.
 intro Member. exact ((proj1 (List.Forall_forall _ _) (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_equations view)) _ Member).
Qed.
Lemma wire_reference {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections ->
 List.In (sink,Fuint width) DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields ->
 Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint width) (Store.acc source (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Member Typed. apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - apply DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.statement_pending. apply List.in_or_app. right. exact Member.
 - exact (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.field_type view _ _ Typed).
Qed.
Theorem raw_instruction_0 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (48390%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=wire_reference view (48504%num) (48390%num) 64 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 2 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 2 right; left; reflexivity).
 have E1:=wire_reference view (46710%num) (48504%num) 64 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 1 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 1 right; left; reflexivity).
 have E2:=wire_reference view (3388%num) (46710%num) 64 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 0 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 0 right; left; reflexivity).
 rewrite E2 E1 E0 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma standard_leaf_0_1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (50268%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 19 15 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50268%num) (48390%num) 19 15
 (node_equation view (50268%num) (@Eprim_unop VarOrder.T (Uextr 19 15) (@Eref VarOrder.T (48390%num))) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 1 right; left; reflexivity)).
 rewrite (raw_instruction_0 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 19 15 (erefl true)).
 exact Leaf.
Qed.
Theorem actual_raw_rs1_0 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (3345%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
(if is_zero (Store.acc (50260%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) then (if is_zero (Store.acc (50011%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) then extract 19 15 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))) else Store.acc (50269%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) else zeros 5).
Proof.
 have [_ Mux]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50003%num) (@Eref VarOrder.T (50011%num)) (50269%num) (50268%num) 5 (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type5 view (50269%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets5; do 0 right; left; reflexivity)) (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type5 view (50268%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets5; do 2 right; left; reflexivity)) Logic.eq_refl (node_equation view (50003%num) (@Emux VarOrder.T (@Eref VarOrder.T (50011%num)) (@Eref VarOrder.T (50269%num)) (@Eref VarOrder.T (50268%num))) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 77 right; left; reflexivity)).
 change (Store.acc (50003%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5) (if is_zero (Store.acc (50011%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) then Store.acc (50268%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc (50269%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Mux.
 have Gate:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.zero_left_gate choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (49907%num) (50260%num) (50003%num) (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type5 view (50003%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets5; do 4 right; left; reflexivity)) (node_equation view (49907%num) (@Emux VarOrder.T (@Eref VarOrder.T (50260%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50003%num))) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 79 right; left; reflexivity)).
 have E0:=wire_reference view (48461%num) (49907%num) 5 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 8 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 8 right; left; reflexivity).
 have E1:=wire_reference view (46667%num) (48461%num) 5 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 7 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 7 right; left; reflexivity).
 have E2:=wire_reference view (3345%num) (46667%num) 5 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 6 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 6 right; left; reflexivity).
 rewrite E2 E1 E0 Gate Mux (standard_leaf_0_1 view).
 destruct (is_zero (Store.acc (50260%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))); destruct (is_zero (Store.acc (50011%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))); rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent; reflexivity.
Qed.
Print Assumptions actual_raw_rs1_0.
Lemma standard_leaf_0_2 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (50265%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 24 20 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50265%num) (48390%num) 24 20
 (node_equation view (50265%num) (@Eprim_unop VarOrder.T (Uextr 24 20) (@Eref VarOrder.T (48390%num))) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 4 right; left; reflexivity)).
 rewrite (raw_instruction_0 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 24 20 (erefl true)).
 exact Leaf.
Qed.
Theorem actual_raw_rs2_0 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (3344%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
(if is_zero (Store.acc (50258%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) then zeros 5 else (if is_zero (Store.acc (50011%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) then extract 24 20 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))) else Store.acc (50266%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have [_ Mux]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50257%num) (@Eref VarOrder.T (50011%num)) (50266%num) (50265%num) 5 (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type5 view (50266%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets5; do 1 right; left; reflexivity)) (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type5 view (50265%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets5; do 3 right; left; reflexivity)) Logic.eq_refl (node_equation view (50257%num) (@Emux VarOrder.T (@Eref VarOrder.T (50011%num)) (@Eref VarOrder.T (50266%num)) (@Eref VarOrder.T (50265%num))) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 78 right; left; reflexivity)).
 change (Store.acc (50257%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5) (if is_zero (Store.acc (50011%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) then Store.acc (50265%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc (50266%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Mux.
 have Gate:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.zero_right_gate choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (49906%num) (50258%num) (50257%num) (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type5 view (50257%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets5; do 5 right; left; reflexivity)) (node_equation view (49906%num) (@Emux VarOrder.T (@Eref VarOrder.T (50258%num)) (@Eref VarOrder.T (50257%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 80 right; left; reflexivity)).
 have E0:=wire_reference view (48460%num) (49906%num) 5 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 11 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 11 right; left; reflexivity).
 have E1:=wire_reference view (46666%num) (48460%num) 5 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 10 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 10 right; left; reflexivity).
 have E2:=wire_reference view (3344%num) (46666%num) 5 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 9 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 9 right; left; reflexivity).
 rewrite E2 E1 E0 Gate Mux (standard_leaf_0_2 view).
 destruct (is_zero (Store.acc (50258%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))); destruct (is_zero (Store.acc (50011%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))); rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent; reflexivity.
Qed.
Print Assumptions actual_raw_rs2_0.
Theorem raw_instruction_1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (48345%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=wire_reference view (48448%num) (48345%num) 64 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 5 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 5 right; left; reflexivity).
 have E1:=wire_reference view (46654%num) (48448%num) 64 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 4 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 4 right; left; reflexivity).
 have E2:=wire_reference view (2999%num) (46654%num) 64 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 3 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 3 right; left; reflexivity).
 rewrite E2 E1 E0 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma standard_leaf_1_1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48883%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 19 15 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48883%num) (48345%num) 19 15
 (node_equation view (48883%num) (@Eprim_unop VarOrder.T (Uextr 19 15) (@Eref VarOrder.T (48345%num))) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 82 right; left; reflexivity)).
 rewrite (raw_instruction_1 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 19 15 (erefl true)).
 exact Leaf.
Qed.
Theorem actual_raw_rs1_1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (2913%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
(if is_zero (Store.acc (48875%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) then (if is_zero (Store.acc (48626%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) then extract 19 15 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))) else Store.acc (48884%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) else zeros 5).
Proof.
 have [_ Mux]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48618%num) (@Eref VarOrder.T (48626%num)) (48884%num) (48883%num) 5 (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type5 view (48884%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets5; do 8 right; left; reflexivity)) (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type5 view (48883%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets5; do 10 right; left; reflexivity)) Logic.eq_refl (node_equation view (48618%num) (@Emux VarOrder.T (@Eref VarOrder.T (48626%num)) (@Eref VarOrder.T (48884%num)) (@Eref VarOrder.T (48883%num))) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 158 right; left; reflexivity)).
 change (Store.acc (48618%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5) (if is_zero (Store.acc (48626%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) then Store.acc (48883%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc (48884%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Mux.
 have Gate:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.zero_left_gate choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48521%num) (48875%num) (48618%num) (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type5 view (48618%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets5; do 12 right; left; reflexivity)) (node_equation view (48521%num) (@Emux VarOrder.T (@Eref VarOrder.T (48875%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (48618%num))) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 160 right; left; reflexivity)).
 have E0:=wire_reference view (48405%num) (48521%num) 5 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 14 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 14 right; left; reflexivity).
 have E1:=wire_reference view (46611%num) (48405%num) 5 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 13 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 13 right; left; reflexivity).
 have E2:=wire_reference view (2913%num) (46611%num) 5 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 12 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 12 right; left; reflexivity).
 rewrite E2 E1 E0 Gate Mux (standard_leaf_1_1 view).
 destruct (is_zero (Store.acc (48875%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))); destruct (is_zero (Store.acc (48626%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))); rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent; reflexivity.
Qed.
Print Assumptions actual_raw_rs1_1.
Lemma standard_leaf_1_2 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48880%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
 (extract 24 20 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48880%num) (48345%num) 24 20
 (node_equation view (48880%num) (@Eprim_unop VarOrder.T (Uextr 24 20) (@Eref VarOrder.T (48345%num))) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 85 right; left; reflexivity)).
 rewrite (raw_instruction_1 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 24 20 (erefl true)).
 exact Leaf.
Qed.
Theorem actual_raw_rs2_1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (2911%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5)
(if is_zero (Store.acc (48873%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) then zeros 5 else (if is_zero (Store.acc (48626%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) then extract 24 20 (MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))) else Store.acc (48881%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have [_ Mux]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48872%num) (@Eref VarOrder.T (48626%num)) (48881%num) (48880%num) 5 (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type5 view (48881%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets5; do 9 right; left; reflexivity)) (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type5 view (48880%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets5; do 11 right; left; reflexivity)) Logic.eq_refl (node_equation view (48872%num) (@Emux VarOrder.T (@Eref VarOrder.T (48626%num)) (@Eref VarOrder.T (48881%num)) (@Eref VarOrder.T (48880%num))) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 159 right; left; reflexivity)).
 change (Store.acc (48872%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5) (if is_zero (Store.acc (48626%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) then Store.acc (48880%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc (48881%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Mux.
 have Gate:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.zero_right_gate choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48520%num) (48873%num) (48872%num) (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type5 view (48872%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets5; do 13 right; left; reflexivity)) (node_equation view (48520%num) (@Emux VarOrder.T (@Eref VarOrder.T (48873%num)) (@Eref VarOrder.T (48872%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 161 right; left; reflexivity)).
 have E0:=wire_reference view (48404%num) (48520%num) 5 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 17 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 17 right; left; reflexivity).
 have E1:=wire_reference view (46610%num) (48404%num) 5 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 16 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 16 right; left; reflexivity).
 have E2:=wire_reference view (2911%num) (46610%num) 5 ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.connections; do 15 right; left; reflexivity) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.typed_fields; do 15 right; left; reflexivity).
 rewrite E2 E1 E0 Gate Mux (standard_leaf_1_2 view).
 destruct (is_zero (Store.acc (48873%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))); destruct (is_zero (Store.acc (48626%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))); rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent; reflexivity.
Qed.
Print Assumptions actual_raw_rs2_1.
End DUTRawRegisterIndex.
