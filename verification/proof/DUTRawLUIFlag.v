From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTDecoderFieldViews DUTRawRegisterSource DecoderEqualitySemantics.
Module DUTRawLUIFlag.
Definition flag second : VarOrder.T := if second then (48603%num) else (49988%num).
Definition is_lui second store := extract 6 0 (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store) == from_nat 7 55.
Lemma actual_lui_0 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (49988%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_lui false (ActualRegisterLane.ActualRegisterLane.lane_store view)].
Proof.
 have OpcodeEquation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (49989%num) (@Eprim_unop VarOrder.T (Uextr 6 0) (@Eref VarOrder.T (48390%num)))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes 608 (erefl true))).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (49989%num) (48390%num) 6 0 OpcodeEquation.
 have [Typ Width]:=DUTDecoderFieldViews.DUTDecoderFieldViews.field_49989 view.
 have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (49988%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49989%num)) (@Econst VarOrder.T (Fuint 6) [::true;true;true;false;true;true]))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes 0 (erefl true))).
 have Flag:=DecoderEqualitySemantics.DecoderEqualitySemantics.equal_right_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (49988%num) (49989%num) 7 6 [::true;true;true;false;true;true] (erefl true) Logic.eq_refl Width Typ Equation.
 change (Store.acc (49988%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::Store.acc (49989%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 7 55]) in Flag.
 have Fit:LoCircuit.LoCircuit.fit (Fuint 7) (extract 6 0 (Store.acc (48390%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))=extract 6 0 (Store.acc (48390%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract. }
 rewrite Leaf Fit in Flag.
 unfold is_lui,DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 0 (erefl true)). exact Flag.
Qed.
Lemma actual_lui_1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48603%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_lui true (ActualRegisterLane.ActualRegisterLane.lane_store view)].
Proof.
 have OpcodeEquation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (48604%num) (@Eprim_unop VarOrder.T (Uextr 6 0) (@Eref VarOrder.T (48345%num)))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes 609 (erefl true))).
 have Leaf:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48604%num) (48345%num) 6 0 OpcodeEquation.
 have [Typ Width]:=DUTDecoderFieldViews.DUTDecoderFieldViews.field_48604 view.
 have Equation:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view (48603%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (48604%num)) (@Econst VarOrder.T (Fuint 6) [::true;true;true;false;true;true]))
 ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes; apply List.in_or_app; left; exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes 1 (erefl true))).
 have Flag:=DecoderEqualitySemantics.DecoderEqualitySemantics.equal_right_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48603%num) (48604%num) 7 6 [::true;true;true;false;true;true] (erefl true) Logic.eq_refl Width Typ Equation.
 change (Store.acc (48603%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::Store.acc (48604%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 7 55]) in Flag.
 have Fit:LoCircuit.LoCircuit.fit (Fuint 7) (extract 6 0 (Store.acc (48345%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))=extract 6 0 (Store.acc (48345%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract. }
 rewrite Leaf Fit in Flag.
 unfold is_lui,DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 0 (erefl true)). exact Flag.
Qed.
Theorem actual_lui {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 Store.acc (flag second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_lui second (ActualRegisterLane.ActualRegisterLane.lane_store view)].
Proof. destruct second; [exact (actual_lui_1 view)|exact (actual_lui_0 view)]. Qed.
Print Assumptions actual_lui.
End DUTRawLUIFlag.
