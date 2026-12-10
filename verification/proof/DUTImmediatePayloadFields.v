From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import DUTImmediatePayloadNodes DUTImmediatePayloadExpressions ImmediatePayloadNodeSemantics DUTRawRegisterIndex.
Module DUTImmediatePayloadFields.
Definition identifier (second:bool) (first:VarOrder.T) := if second then N.sub first 1385 else first.
Definition instruction_word (second:bool) (store:Store.t) := MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (if second then 2999%num else 3388%num) store).
Lemma field_50189 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50189%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50189%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50189 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48804%num) (@Eprim_unop VarOrder.T (Uextr 3 2) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 176 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48804%num) (48345%num) 3 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50189.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 3 2 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50189%num) (@Eprim_unop VarOrder.T (Uextr 3 2) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 0 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50189%num) (48390%num) 3 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50189.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 3 2 (erefl true)). exact Value.
Qed.
Lemma field_50188 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50188%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50188%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50188 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48803%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 177 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48803%num) (48345%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50188.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50188%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 1 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50188%num) (48390%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50188.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
Qed.
Lemma field_50187 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50187%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50187%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50187 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48802%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48804%num)) (@Eref VarOrder.T (48803%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 178 (erefl true))).
   have [TL VL]:=field_50189 view true.
   have [TR VR]:=field_50188 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48802%num)
   (@Eref VarOrder.T (48804%num)) (@Eref VarOrder.T (48803%num)) 2 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50189 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50188 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50189 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50188 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50187%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50189%num)) (@Eref VarOrder.T (50188%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 2 (erefl true))).
   have [TL VL]:=field_50189 view false.
   have [TR VR]:=field_50188 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50187%num)
   (@Eref VarOrder.T (50189%num)) (@Eref VarOrder.T (50188%num)) 2 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50189 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50188 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50189 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50188 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50190 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50190%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50190%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50190 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48805%num) (@Eprim_unop VarOrder.T (Uextr 6 4) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 179 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48805%num) (48345%num) 6 4 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50190.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 4 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50190%num) (@Eprim_unop VarOrder.T (Uextr 6 4) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 3 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50190%num) (48390%num) 6 4 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50190.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 4 (erefl true)). exact Value.
Qed.
Lemma field_50186 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50186%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 /\
 Store.acc (identifier second (50186%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50186 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48801%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48805%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 180 (erefl true))).
   have [TL VL]:=field_50190 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48801%num)
   (@Eref VarOrder.T (48805%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 3 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50190 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50190 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50186%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50190%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 4 (erefl true))).
   have [TL VL]:=field_50190 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50186%num)
   (@Eref VarOrder.T (50190%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 3 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50190 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50190 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50185 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50185%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 8 /\
 Store.acc (identifier second (50185%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50185 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48800%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48802%num)) (@Eref VarOrder.T (48801%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 181 (erefl true))).
   have [TL VL]:=field_50187 view true.
   have [TR VR]:=field_50186 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48800%num)
   (@Eref VarOrder.T (48802%num)) (@Eref VarOrder.T (48801%num)) 3 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50187 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50186 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50187 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50186 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50185%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50187%num)) (@Eref VarOrder.T (50186%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 5 (erefl true))).
   have [TL VL]:=field_50187 view false.
   have [TR VR]:=field_50186 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50185%num)
   (@Eref VarOrder.T (50187%num)) (@Eref VarOrder.T (50186%num)) 3 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50187 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50186 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50187 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50186 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50075 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50075%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50075%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50075 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48690%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48800%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 182 (erefl true))).
   have [TR VR]:=field_50185 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48690%num)
   (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48800%num)) 56 8 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50185 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50185 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50075%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50185%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 6 (erefl true))).
   have [TR VR]:=field_50185 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50075%num)
   (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50185%num)) 56 8 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50185 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50185 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50183 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50183%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50183%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50183 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48798%num) (@Eprim_unop VarOrder.T (Uextr 4 2) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 183 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48798%num) (48345%num) 4 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50183.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 4 2 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50183%num) (@Eprim_unop VarOrder.T (Uextr 4 2) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 7 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50183%num) (48390%num) 4 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50183.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 4 2 (erefl true)). exact Value.
Qed.
Lemma field_50182 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50182%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50182%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50182 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48797%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 184 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48797%num) (48345%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50182.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50182%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 8 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50182%num) (48390%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50182.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
Qed.
Lemma field_50181 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50181%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4 /\
 Store.acc (identifier second (50181%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50181 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48796%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48798%num)) (@Eref VarOrder.T (48797%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 185 (erefl true))).
   have [TL VL]:=field_50183 view true.
   have [TR VR]:=field_50182 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48796%num)
   (@Eref VarOrder.T (48798%num)) (@Eref VarOrder.T (48797%num)) 3 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50183 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50182 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50183 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50182 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50181%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50183%num)) (@Eref VarOrder.T (50182%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 9 (erefl true))).
   have [TL VL]:=field_50183 view false.
   have [TR VR]:=field_50182 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50181%num)
   (@Eref VarOrder.T (50183%num)) (@Eref VarOrder.T (50182%num)) 3 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50183 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50182 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50183 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50182 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50184 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50184%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50184%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50184 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48799%num) (@Eprim_unop VarOrder.T (Uextr 6 5) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 186 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48799%num) (48345%num) 6 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50184.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 5 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50184%num) (@Eprim_unop VarOrder.T (Uextr 6 5) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 10 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50184%num) (48390%num) 6 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50184.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 5 (erefl true)). exact Value.
Qed.
Lemma field_50180 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50180%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 /\
 Store.acc (identifier second (50180%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50180 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48795%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48799%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 187 (erefl true))).
   have [TL VL]:=field_50184 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48795%num)
   (@Eref VarOrder.T (48799%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) 2 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50184 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50184 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50180%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50184%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 11 (erefl true))).
   have [TL VL]:=field_50184 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50180%num)
   (@Eref VarOrder.T (50184%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) 2 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50184 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50184 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50179 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50179%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 9 /\
 Store.acc (identifier second (50179%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50179 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48794%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48796%num)) (@Eref VarOrder.T (48795%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 188 (erefl true))).
   have [TL VL]:=field_50181 view true.
   have [TR VR]:=field_50180 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48794%num)
   (@Eref VarOrder.T (48796%num)) (@Eref VarOrder.T (48795%num)) 4 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50181 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50180 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50181 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50180 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50179%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50181%num)) (@Eref VarOrder.T (50180%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 12 (erefl true))).
   have [TL VL]:=field_50181 view false.
   have [TR VR]:=field_50180 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50179%num)
   (@Eref VarOrder.T (50181%num)) (@Eref VarOrder.T (50180%num)) 4 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50181 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50180 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50181 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50180 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50073 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50073%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50073%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50073 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48688%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 55) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48794%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 189 (erefl true))).
   have [TR VR]:=field_50179 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48688%num)
   (@Econst VarOrder.T (Fuint 55) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48794%num)) 55 9 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50179 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50179 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50073%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 55) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50179%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 13 (erefl true))).
   have [TR VR]:=field_50179 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50073%num)
   (@Econst VarOrder.T (Fuint 55) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50179%num)) 55 9 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50179 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50179 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50178 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50178%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50178%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50178 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48793%num) (@Eprim_unop VarOrder.T (Uextr 8 7) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 190 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48793%num) (48345%num) 8 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50178.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 8 7 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50178%num) (@Eprim_unop VarOrder.T (Uextr 8 7) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 14 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50178%num) (48390%num) 8 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50178.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 8 7 (erefl true)). exact Value.
Qed.
Lemma field_50177 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50177%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4 /\
 Store.acc (identifier second (50177%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50177 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48792%num) (@Eprim_unop VarOrder.T (Uextr 12 9) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 191 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48792%num) (48345%num) 12 9 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50177.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 9 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50177%num) (@Eprim_unop VarOrder.T (Uextr 12 9) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 15 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50177%num) (48390%num) 12 9 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50177.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 9 (erefl true)). exact Value.
Qed.
Lemma field_50176 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50176%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 6 /\
 Store.acc (identifier second (50176%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50176 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48791%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48793%num)) (@Eref VarOrder.T (48792%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 192 (erefl true))).
   have [TL VL]:=field_50178 view true.
   have [TR VR]:=field_50177 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48791%num)
   (@Eref VarOrder.T (48793%num)) (@Eref VarOrder.T (48792%num)) 2 4 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50178 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50177 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50178 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50177 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50176%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50178%num)) (@Eref VarOrder.T (50177%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 16 (erefl true))).
   have [TL VL]:=field_50178 view false.
   have [TR VR]:=field_50177 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50176%num)
   (@Eref VarOrder.T (50178%num)) (@Eref VarOrder.T (50177%num)) 2 4 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50178 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50177 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50178 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50177 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50175 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50175%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 8 /\
 Store.acc (identifier second (50175%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50175 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48790%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48791%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 193 (erefl true))).
   have [TL VL]:=field_50176 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48790%num)
   (@Eref VarOrder.T (48791%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 6 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50176 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50176 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50175%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50176%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 17 (erefl true))).
   have [TL VL]:=field_50176 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50175%num)
   (@Eref VarOrder.T (50176%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 6 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50176 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50176 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50071 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50071%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50071%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50071 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48686%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48790%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 194 (erefl true))).
   have [TR VR]:=field_50175 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48686%num)
   (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48790%num)) 56 8 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50175 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50175 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50071%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50175%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 18 (erefl true))).
   have [TR VR]:=field_50175 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50071%num)
   (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50175%num)) 56 8 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50175 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50175 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50174 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50174%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50174%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50174 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48789%num) (@Eprim_unop VarOrder.T (Uextr 9 7) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 195 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48789%num) (48345%num) 9 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50174.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 9 7 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50174%num) (@Eprim_unop VarOrder.T (Uextr 9 7) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 19 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50174%num) (48390%num) 9 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50174.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 9 7 (erefl true)). exact Value.
Qed.
Lemma field_50173 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50173%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50173%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50173 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48788%num) (@Eprim_unop VarOrder.T (Uextr 12 10) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 196 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48788%num) (48345%num) 12 10 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50173.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 10 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50173%num) (@Eprim_unop VarOrder.T (Uextr 12 10) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 20 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50173%num) (48390%num) 12 10 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50173.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 10 (erefl true)). exact Value.
Qed.
Lemma field_50172 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50172%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 6 /\
 Store.acc (identifier second (50172%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50172 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48787%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48789%num)) (@Eref VarOrder.T (48788%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 197 (erefl true))).
   have [TL VL]:=field_50174 view true.
   have [TR VR]:=field_50173 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48787%num)
   (@Eref VarOrder.T (48789%num)) (@Eref VarOrder.T (48788%num)) 3 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50174 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50173 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50174 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50173 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50172%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50174%num)) (@Eref VarOrder.T (50173%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 21 (erefl true))).
   have [TL VL]:=field_50174 view false.
   have [TR VR]:=field_50173 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50172%num)
   (@Eref VarOrder.T (50174%num)) (@Eref VarOrder.T (50173%num)) 3 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50174 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50173 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50174 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50173 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50171 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50171%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 9 /\
 Store.acc (identifier second (50171%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50171 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48786%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48787%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 198 (erefl true))).
   have [TL VL]:=field_50172 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48786%num)
   (@Eref VarOrder.T (48787%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) 6 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50172 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50172 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50171%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50172%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 22 (erefl true))).
   have [TL VL]:=field_50172 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50171%num)
   (@Eref VarOrder.T (50172%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) 6 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50172 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50172 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50069 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50069%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50069%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50069 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48684%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 55) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48786%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 199 (erefl true))).
   have [TR VR]:=field_50171 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48684%num)
   (@Econst VarOrder.T (Fuint 55) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48786%num)) 55 9 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50171 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50171 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50069%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 55) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50171%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 23 (erefl true))).
   have [TR VR]:=field_50171 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50069%num)
   (@Econst VarOrder.T (Fuint 55) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50171%num)) 55 9 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50171 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50171 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50169 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50169%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50169%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50169 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48784%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 200 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48784%num) (48345%num) 5 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50169.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 5 5 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50169%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 24 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50169%num) (48390%num) 5 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50169.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 5 5 (erefl true)). exact Value.
Qed.
Lemma field_50168 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50168%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50168%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50168 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48783%num) (@Eprim_unop VarOrder.T (Uextr 12 10) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 201 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48783%num) (48345%num) 12 10 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50168.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 10 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50168%num) (@Eprim_unop VarOrder.T (Uextr 12 10) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 25 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50168%num) (48390%num) 12 10 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50168.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 10 (erefl true)). exact Value.
Qed.
Lemma field_50167 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50167%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4 /\
 Store.acc (identifier second (50167%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50167 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48782%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48784%num)) (@Eref VarOrder.T (48783%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 202 (erefl true))).
   have [TL VL]:=field_50169 view true.
   have [TR VR]:=field_50168 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48782%num)
   (@Eref VarOrder.T (48784%num)) (@Eref VarOrder.T (48783%num)) 1 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50169 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50168 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50169 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50168 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50167%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50169%num)) (@Eref VarOrder.T (50168%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 26 (erefl true))).
   have [TL VL]:=field_50169 view false.
   have [TR VR]:=field_50168 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50167%num)
   (@Eref VarOrder.T (50169%num)) (@Eref VarOrder.T (50168%num)) 1 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50169 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50168 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50169 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50168 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50170 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50170%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50170%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50170 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48785%num) (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 203 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48785%num) (48345%num) 6 6 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50170.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 6 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50170%num) (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 27 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50170%num) (48390%num) 6 6 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50170.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 6 (erefl true)). exact Value.
Qed.
Lemma field_50166 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50166%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50166%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50166 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48781%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48785%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 204 (erefl true))).
   have [TL VL]:=field_50170 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48781%num)
   (@Eref VarOrder.T (48785%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 1 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50170 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50170 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50166%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50170%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 28 (erefl true))).
   have [TL VL]:=field_50170 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50166%num)
   (@Eref VarOrder.T (50170%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 1 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50170 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50170 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50165 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50165%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 7 /\
 Store.acc (identifier second (50165%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50165 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48780%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48782%num)) (@Eref VarOrder.T (48781%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 205 (erefl true))).
   have [TL VL]:=field_50167 view true.
   have [TR VR]:=field_50166 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48780%num)
   (@Eref VarOrder.T (48782%num)) (@Eref VarOrder.T (48781%num)) 4 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50167 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50166 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50167 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50166 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50165%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50167%num)) (@Eref VarOrder.T (50166%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 29 (erefl true))).
   have [TL VL]:=field_50167 view false.
   have [TR VR]:=field_50166 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50165%num)
   (@Eref VarOrder.T (50167%num)) (@Eref VarOrder.T (50166%num)) 4 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50167 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50166 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50167 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50166 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50067 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50067%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50067%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50067 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48682%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 57) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48780%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 206 (erefl true))).
   have [TR VR]:=field_50165 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48682%num)
   (@Econst VarOrder.T (Fuint 57) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48780%num)) 57 7 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50165 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50165 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50067%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 57) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50165%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 30 (erefl true))).
   have [TR VR]:=field_50165 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50067%num)
   (@Econst VarOrder.T (Fuint 57) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50165%num)) 57 7 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50165 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50165 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50164 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50164%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50164%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50164 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48779%num) (@Eprim_unop VarOrder.T (Uextr 6 5) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 207 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48779%num) (48345%num) 6 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50164.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 5 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50164%num) (@Eprim_unop VarOrder.T (Uextr 6 5) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 31 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50164%num) (48390%num) 6 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50164.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 5 (erefl true)). exact Value.
Qed.
Lemma field_50163 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50163%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50163%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50163 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48778%num) (@Eprim_unop VarOrder.T (Uextr 12 10) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 208 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48778%num) (48345%num) 12 10 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50163.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 10 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50163%num) (@Eprim_unop VarOrder.T (Uextr 12 10) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 32 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50163%num) (48390%num) 12 10 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50163.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 10 (erefl true)). exact Value.
Qed.
Lemma field_50162 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50162%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 /\
 Store.acc (identifier second (50162%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50162 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48777%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48779%num)) (@Eref VarOrder.T (48778%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 209 (erefl true))).
   have [TL VL]:=field_50164 view true.
   have [TR VR]:=field_50163 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48777%num)
   (@Eref VarOrder.T (48779%num)) (@Eref VarOrder.T (48778%num)) 2 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50164 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50163 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50164 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50163 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50162%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50164%num)) (@Eref VarOrder.T (50163%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 33 (erefl true))).
   have [TL VL]:=field_50164 view false.
   have [TR VR]:=field_50163 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50162%num)
   (@Eref VarOrder.T (50164%num)) (@Eref VarOrder.T (50163%num)) 2 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50164 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50163 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50164 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50163 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50161 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50161%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 8 /\
 Store.acc (identifier second (50161%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50161 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48776%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48777%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 210 (erefl true))).
   have [TL VL]:=field_50162 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48776%num)
   (@Eref VarOrder.T (48777%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) 5 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50162 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50162 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50161%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50162%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 34 (erefl true))).
   have [TL VL]:=field_50162 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50161%num)
   (@Eref VarOrder.T (50162%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) 5 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50162 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50162 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50065 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50065%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50065%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50065 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48680%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48776%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 211 (erefl true))).
   have [TR VR]:=field_50161 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48680%num)
   (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48776%num)) 56 8 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50161 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50161 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50065%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50161%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 35 (erefl true))).
   have [TR VR]:=field_50161 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50065%num)
   (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50161%num)) 56 8 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50161 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50161 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50159 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50159%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50159%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50159 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48774%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 212 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48774%num) (48345%num) 5 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50159.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 5 5 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50159%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 36 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50159%num) (48390%num) 5 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50159.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 5 5 (erefl true)). exact Value.
Qed.
Lemma field_50158 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50158%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50158%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50158 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48773%num) (@Eprim_unop VarOrder.T (Uextr 12 10) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 213 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48773%num) (48345%num) 12 10 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50158.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 10 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50158%num) (@Eprim_unop VarOrder.T (Uextr 12 10) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 37 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50158%num) (48390%num) 12 10 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50158.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 10 (erefl true)). exact Value.
Qed.
Lemma field_50157 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50157%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4 /\
 Store.acc (identifier second (50157%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50157 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48772%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48774%num)) (@Eref VarOrder.T (48773%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 214 (erefl true))).
   have [TL VL]:=field_50159 view true.
   have [TR VR]:=field_50158 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48772%num)
   (@Eref VarOrder.T (48774%num)) (@Eref VarOrder.T (48773%num)) 1 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50159 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50158 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50159 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50158 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50157%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50159%num)) (@Eref VarOrder.T (50158%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 38 (erefl true))).
   have [TL VL]:=field_50159 view false.
   have [TR VR]:=field_50158 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50157%num)
   (@Eref VarOrder.T (50159%num)) (@Eref VarOrder.T (50158%num)) 1 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50159 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50158 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50159 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50158 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50160 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50160%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50160%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50160 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48775%num) (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 215 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48775%num) (48345%num) 6 6 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50160.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 6 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50160%num) (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 39 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50160%num) (48390%num) 6 6 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50160.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 6 (erefl true)). exact Value.
Qed.
Lemma field_50156 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50156%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50156%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50156 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48771%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48775%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 216 (erefl true))).
   have [TL VL]:=field_50160 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48771%num)
   (@Eref VarOrder.T (48775%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 1 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50160 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50160 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50156%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50160%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 40 (erefl true))).
   have [TL VL]:=field_50160 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50156%num)
   (@Eref VarOrder.T (50160%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 1 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50160 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50160 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50155 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50155%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 7 /\
 Store.acc (identifier second (50155%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50155 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48770%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48772%num)) (@Eref VarOrder.T (48771%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 217 (erefl true))).
   have [TL VL]:=field_50157 view true.
   have [TR VR]:=field_50156 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48770%num)
   (@Eref VarOrder.T (48772%num)) (@Eref VarOrder.T (48771%num)) 4 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50157 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50156 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50157 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50156 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50155%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50157%num)) (@Eref VarOrder.T (50156%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 41 (erefl true))).
   have [TL VL]:=field_50157 view false.
   have [TR VR]:=field_50156 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50155%num)
   (@Eref VarOrder.T (50157%num)) (@Eref VarOrder.T (50156%num)) 4 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50157 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50156 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50157 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50156 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50063 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50063%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50063%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50063 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48678%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 57) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48770%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 218 (erefl true))).
   have [TR VR]:=field_50155 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48678%num)
   (@Econst VarOrder.T (Fuint 57) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48770%num)) 57 7 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50155 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50155 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50063%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 57) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50155%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 42 (erefl true))).
   have [TR VR]:=field_50155 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50063%num)
   (@Econst VarOrder.T (Fuint 57) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50155%num)) 57 7 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50155 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50155 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50154 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50154%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50154%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50154 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48769%num) (@Eprim_unop VarOrder.T (Uextr 6 5) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 219 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48769%num) (48345%num) 6 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50154.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 5 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50154%num) (@Eprim_unop VarOrder.T (Uextr 6 5) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 43 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50154%num) (48390%num) 6 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50154.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 5 (erefl true)). exact Value.
Qed.
Lemma field_50153 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50153%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50153%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50153 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48768%num) (@Eprim_unop VarOrder.T (Uextr 12 10) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 220 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48768%num) (48345%num) 12 10 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50153.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 10 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50153%num) (@Eprim_unop VarOrder.T (Uextr 12 10) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 44 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50153%num) (48390%num) 12 10 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50153.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 10 (erefl true)). exact Value.
Qed.
Lemma field_50152 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50152%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 /\
 Store.acc (identifier second (50152%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50152 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48767%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48769%num)) (@Eref VarOrder.T (48768%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 221 (erefl true))).
   have [TL VL]:=field_50154 view true.
   have [TR VR]:=field_50153 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48767%num)
   (@Eref VarOrder.T (48769%num)) (@Eref VarOrder.T (48768%num)) 2 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50154 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50153 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50154 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50153 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50152%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50154%num)) (@Eref VarOrder.T (50153%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 45 (erefl true))).
   have [TL VL]:=field_50154 view false.
   have [TR VR]:=field_50153 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50152%num)
   (@Eref VarOrder.T (50154%num)) (@Eref VarOrder.T (50153%num)) 2 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50154 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50153 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50154 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50153 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50151 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50151%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 8 /\
 Store.acc (identifier second (50151%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50151 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48766%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48767%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 222 (erefl true))).
   have [TL VL]:=field_50152 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48766%num)
   (@Eref VarOrder.T (48767%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) 5 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50152 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50152 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50151%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50152%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 46 (erefl true))).
   have [TL VL]:=field_50152 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50151%num)
   (@Eref VarOrder.T (50152%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) 5 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50152 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50152 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50061 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50061%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50061%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50061 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48676%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48766%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 223 (erefl true))).
   have [TR VR]:=field_50151 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48676%num)
   (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48766%num)) 56 8 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50151 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50151 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50061%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50151%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 47 (erefl true))).
   have [TR VR]:=field_50151 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50061%num)
   (@Econst VarOrder.T (Fuint 56) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50151%num)) 56 8 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50151 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50151 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50143 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50143%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50143%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50143 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48758%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 224 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48758%num) (48345%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50143.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50143%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 48 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50143%num) (48390%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50143.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
Qed.
Lemma field_50142 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50142%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50142%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50142 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48757%num) (@Eprim_unop VarOrder.T (Uextr 8 8) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 225 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48757%num) (48345%num) 8 8 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50142.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 8 8 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50142%num) (@Eprim_unop VarOrder.T (Uextr 8 8) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 49 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50142%num) (48390%num) 8 8 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50142.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 8 8 (erefl true)). exact Value.
Qed.
Lemma field_50141 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50141%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50141%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50141 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48756%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48758%num)) (@Eref VarOrder.T (48757%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 226 (erefl true))).
   have [TL VL]:=field_50143 view true.
   have [TR VR]:=field_50142 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48756%num)
   (@Eref VarOrder.T (48758%num)) (@Eref VarOrder.T (48757%num)) 1 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50143 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50142 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50143 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50142 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50141%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50143%num)) (@Eref VarOrder.T (50142%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 50 (erefl true))).
   have [TL VL]:=field_50143 view false.
   have [TR VR]:=field_50142 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50141%num)
   (@Eref VarOrder.T (50143%num)) (@Eref VarOrder.T (50142%num)) 1 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50143 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50142 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50143 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50142 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50140 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50140%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50140%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50140 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48755%num) (@Eprim_unop VarOrder.T (Uextr 10 9) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 227 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48755%num) (48345%num) 10 9 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50140.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 10 9 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50140%num) (@Eprim_unop VarOrder.T (Uextr 10 9) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 51 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50140%num) (48390%num) 10 9 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50140.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 10 9 (erefl true)). exact Value.
Qed.
Lemma field_50139 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50139%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4 /\
 Store.acc (identifier second (50139%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50139 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48754%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48756%num)) (@Eref VarOrder.T (48755%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 228 (erefl true))).
   have [TL VL]:=field_50141 view true.
   have [TR VR]:=field_50140 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48754%num)
   (@Eref VarOrder.T (48756%num)) (@Eref VarOrder.T (48755%num)) 2 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50141 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50140 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50141 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50140 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50139%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50141%num)) (@Eref VarOrder.T (50140%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 52 (erefl true))).
   have [TL VL]:=field_50141 view false.
   have [TR VR]:=field_50140 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50139%num)
   (@Eref VarOrder.T (50141%num)) (@Eref VarOrder.T (50140%num)) 2 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50141 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50140 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50141 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50140 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50145 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50145%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50145%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50145 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48760%num) (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 229 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48760%num) (48345%num) 6 6 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50145.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 6 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50145%num) (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 53 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50145%num) (48390%num) 6 6 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50145.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 6 (erefl true)). exact Value.
Qed.
Lemma field_50144 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50144%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50144%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50144 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48759%num) (@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 230 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48759%num) (48345%num) 7 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50144.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 7 7 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50144%num) (@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 54 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50144%num) (48390%num) 7 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50144.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 7 7 (erefl true)). exact Value.
Qed.
Lemma field_50138 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50138%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50138%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50138 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48753%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48760%num)) (@Eref VarOrder.T (48759%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 231 (erefl true))).
   have [TL VL]:=field_50145 view true.
   have [TR VR]:=field_50144 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48753%num)
   (@Eref VarOrder.T (48760%num)) (@Eref VarOrder.T (48759%num)) 1 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50145 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50144 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50145 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50144 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50138%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50145%num)) (@Eref VarOrder.T (50144%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 55 (erefl true))).
   have [TL VL]:=field_50145 view false.
   have [TR VR]:=field_50144 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50138%num)
   (@Eref VarOrder.T (50145%num)) (@Eref VarOrder.T (50144%num)) 1 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50145 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50144 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50145 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50144 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50137 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50137%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 6 /\
 Store.acc (identifier second (50137%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50137 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48752%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48754%num)) (@Eref VarOrder.T (48753%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 232 (erefl true))).
   have [TL VL]:=field_50139 view true.
   have [TR VR]:=field_50138 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48752%num)
   (@Eref VarOrder.T (48754%num)) (@Eref VarOrder.T (48753%num)) 4 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50139 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50138 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50139 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50138 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50137%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50139%num)) (@Eref VarOrder.T (50138%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 56 (erefl true))).
   have [TL VL]:=field_50139 view false.
   have [TR VR]:=field_50138 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50137%num)
   (@Eref VarOrder.T (50139%num)) (@Eref VarOrder.T (50138%num)) 4 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50139 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50138 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50139 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50138 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50149 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50149%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50149%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50149 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48764%num) (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 233 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48764%num) (48345%num) 2 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50149.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 2 2 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50149%num) (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 57 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50149%num) (48390%num) 2 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50149.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 2 2 (erefl true)). exact Value.
Qed.
Lemma field_50148 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50148%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50148%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50148 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48763%num) (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 234 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48763%num) (48345%num) 11 11 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50148.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 11 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50148%num) (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 58 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50148%num) (48390%num) 11 11 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50148.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 11 (erefl true)). exact Value.
Qed.
Lemma field_50147 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50147%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50147%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50147 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48762%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48764%num)) (@Eref VarOrder.T (48763%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 235 (erefl true))).
   have [TL VL]:=field_50149 view true.
   have [TR VR]:=field_50148 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48762%num)
   (@Eref VarOrder.T (48764%num)) (@Eref VarOrder.T (48763%num)) 1 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50149 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50148 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50149 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50148 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50147%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50149%num)) (@Eref VarOrder.T (50148%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 59 (erefl true))).
   have [TL VL]:=field_50149 view false.
   have [TR VR]:=field_50148 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50147%num)
   (@Eref VarOrder.T (50149%num)) (@Eref VarOrder.T (50148%num)) 1 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50149 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50148 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50149 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50148 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50150 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50150%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50150%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50150 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48765%num) (@Eprim_unop VarOrder.T (Uextr 5 3) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 236 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48765%num) (48345%num) 5 3 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50150.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 5 3 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50150%num) (@Eprim_unop VarOrder.T (Uextr 5 3) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 60 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50150%num) (48390%num) 5 3 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50150.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 5 3 (erefl true)). exact Value.
Qed.
Lemma field_50146 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50146%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4 /\
 Store.acc (identifier second (50146%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50146 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48761%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48765%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 237 (erefl true))).
   have [TL VL]:=field_50150 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48761%num)
   (@Eref VarOrder.T (48765%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) 3 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50150 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50150 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50146%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50150%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 61 (erefl true))).
   have [TL VL]:=field_50150 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50146%num)
   (@Eref VarOrder.T (50150%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) 3 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50150 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50150 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50136 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50136%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 6 /\
 Store.acc (identifier second (50136%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50136 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48751%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48762%num)) (@Eref VarOrder.T (48761%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 238 (erefl true))).
   have [TL VL]:=field_50147 view true.
   have [TR VR]:=field_50146 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48751%num)
   (@Eref VarOrder.T (48762%num)) (@Eref VarOrder.T (48761%num)) 2 4 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50147 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50146 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50147 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50146 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50136%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50147%num)) (@Eref VarOrder.T (50146%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 62 (erefl true))).
   have [TL VL]:=field_50147 view false.
   have [TR VR]:=field_50146 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50136%num)
   (@Eref VarOrder.T (50147%num)) (@Eref VarOrder.T (50146%num)) 2 4 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50147 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50146 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50147 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50146 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50132 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50132%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 12 /\
 Store.acc (identifier second (50132%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50132 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48747%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48752%num)) (@Eref VarOrder.T (48751%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 239 (erefl true))).
   have [TL VL]:=field_50137 view true.
   have [TR VR]:=field_50136 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48747%num)
   (@Eref VarOrder.T (48752%num)) (@Eref VarOrder.T (48751%num)) 6 6 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50137 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50136 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50137 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50136 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50132%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50137%num)) (@Eref VarOrder.T (50136%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 63 (erefl true))).
   have [TL VL]:=field_50137 view false.
   have [TR VR]:=field_50136 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50132%num)
   (@Eref VarOrder.T (50137%num)) (@Eref VarOrder.T (50136%num)) 6 6 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50137 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50136 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50137 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50136 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50135 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50135%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50135%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50135 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48750%num) (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (48747%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 240 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48750%num) (48747%num) 11 11 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50135.
   rewrite (proj2 (field_50132 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50135%num) (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (50132%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 64 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50135%num) (50132%num) 11 11 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50135.
   rewrite (proj2 (field_50132 view false)) in Value. exact Value.
Qed.
Lemma field_50134 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50134%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50134%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50134 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48749%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (48750%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 241 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48749%num) (48750%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50134.
   rewrite (proj2 (field_50135 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50134%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (50135%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 65 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50134%num) (50135%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50134.
   rewrite (proj2 (field_50135 view false)) in Value. exact Value.
Qed.
Lemma field_50133 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50133%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 52 /\
 Store.acc (identifier second (50133%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50133 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48748%num) (@Emux VarOrder.T (@Eref VarOrder.T (48749%num)) (@Econst VarOrder.T (Fuint 52) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 52) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 242 (erefl true))).
   have [_ Condition]:=field_50134 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48748%num) (48749%num) 52 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50133%num) (@Emux VarOrder.T (@Eref VarOrder.T (50134%num)) (@Econst VarOrder.T (Fuint 52) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 52) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 66 (erefl true))).
   have [_ Condition]:=field_50134 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50133%num) (50134%num) 52 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
Qed.
Lemma field_50059 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50059%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50059%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50059 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48674%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48748%num)) (@Eref VarOrder.T (48747%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 243 (erefl true))).
   have [TL VL]:=field_50133 view true.
   have [TR VR]:=field_50132 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48674%num)
   (@Eref VarOrder.T (48748%num)) (@Eref VarOrder.T (48747%num)) 52 12 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50133 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50132 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50133 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50132 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50059%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50133%num)) (@Eref VarOrder.T (50132%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 67 (erefl true))).
   have [TL VL]:=field_50133 view false.
   have [TR VR]:=field_50132 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50059%num)
   (@Eref VarOrder.T (50133%num)) (@Eref VarOrder.T (50132%num)) 52 12 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50133 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50132 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50133 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50132 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50128 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50128%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50128%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50128 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48743%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 244 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48743%num) (48345%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50128.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50128%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 68 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50128%num) (48390%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50128.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
Qed.
Lemma field_50127 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50127%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50127%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50127 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48742%num) (@Eprim_unop VarOrder.T (Uextr 6 5) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 245 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48742%num) (48345%num) 6 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50127.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 5 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50127%num) (@Eprim_unop VarOrder.T (Uextr 6 5) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 69 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50127%num) (48390%num) 6 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50127.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 5 (erefl true)). exact Value.
Qed.
Lemma field_50126 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50126%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50126%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50126 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48741%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48743%num)) (@Eref VarOrder.T (48742%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 246 (erefl true))).
   have [TL VL]:=field_50128 view true.
   have [TR VR]:=field_50127 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48741%num)
   (@Eref VarOrder.T (48743%num)) (@Eref VarOrder.T (48742%num)) 1 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50128 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50127 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50128 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50127 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50126%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50128%num)) (@Eref VarOrder.T (50127%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 70 (erefl true))).
   have [TL VL]:=field_50128 view false.
   have [TR VR]:=field_50127 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50126%num)
   (@Eref VarOrder.T (50128%num)) (@Eref VarOrder.T (50127%num)) 1 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50128 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50127 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50128 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50127 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50125 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50125%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50125%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50125 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48740%num) (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 247 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48740%num) (48345%num) 2 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50125.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 2 2 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50125%num) (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 71 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50125%num) (48390%num) 2 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50125.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 2 2 (erefl true)). exact Value.
Qed.
Lemma field_50124 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50124%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4 /\
 Store.acc (identifier second (50124%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50124 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48739%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48741%num)) (@Eref VarOrder.T (48740%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 248 (erefl true))).
   have [TL VL]:=field_50126 view true.
   have [TR VR]:=field_50125 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48739%num)
   (@Eref VarOrder.T (48741%num)) (@Eref VarOrder.T (48740%num)) 3 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50126 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50125 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50126 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50125 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50124%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50126%num)) (@Eref VarOrder.T (50125%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 72 (erefl true))).
   have [TL VL]:=field_50126 view false.
   have [TR VR]:=field_50125 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50124%num)
   (@Eref VarOrder.T (50126%num)) (@Eref VarOrder.T (50125%num)) 3 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50126 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50125 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50126 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50125 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50131 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50131%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50131%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50131 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48746%num) (@Eprim_unop VarOrder.T (Uextr 11 10) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 249 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48746%num) (48345%num) 11 10 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50131.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 10 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50131%num) (@Eprim_unop VarOrder.T (Uextr 11 10) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 73 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50131%num) (48390%num) 11 10 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50131.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 10 (erefl true)). exact Value.
Qed.
Lemma field_50130 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50130%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50130%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50130 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48745%num) (@Eprim_unop VarOrder.T (Uextr 4 3) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 250 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48745%num) (48345%num) 4 3 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50130.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 4 3 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50130%num) (@Eprim_unop VarOrder.T (Uextr 4 3) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 74 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50130%num) (48390%num) 4 3 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50130.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 4 3 (erefl true)). exact Value.
Qed.
Lemma field_50129 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50129%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4 /\
 Store.acc (identifier second (50129%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50129 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48744%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48746%num)) (@Eref VarOrder.T (48745%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 251 (erefl true))).
   have [TL VL]:=field_50131 view true.
   have [TR VR]:=field_50130 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48744%num)
   (@Eref VarOrder.T (48746%num)) (@Eref VarOrder.T (48745%num)) 2 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50131 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50130 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50131 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50130 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50129%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50131%num)) (@Eref VarOrder.T (50130%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 75 (erefl true))).
   have [TL VL]:=field_50131 view false.
   have [TR VR]:=field_50130 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50129%num)
   (@Eref VarOrder.T (50131%num)) (@Eref VarOrder.T (50130%num)) 2 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50131 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50130 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50131 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50130 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50123 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50123%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 /\
 Store.acc (identifier second (50123%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50123 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48738%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48744%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 252 (erefl true))).
   have [TL VL]:=field_50129 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48738%num)
   (@Eref VarOrder.T (48744%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) 4 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50129 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50129 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50123%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50129%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 76 (erefl true))).
   have [TL VL]:=field_50129 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50123%num)
   (@Eref VarOrder.T (50129%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) 4 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50129 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50129 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50119 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50119%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 9 /\
 Store.acc (identifier second (50119%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50119 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48734%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48739%num)) (@Eref VarOrder.T (48738%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 253 (erefl true))).
   have [TL VL]:=field_50124 view true.
   have [TR VR]:=field_50123 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48734%num)
   (@Eref VarOrder.T (48739%num)) (@Eref VarOrder.T (48738%num)) 4 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50124 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50123 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50124 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50123 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50119%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50124%num)) (@Eref VarOrder.T (50123%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 77 (erefl true))).
   have [TL VL]:=field_50124 view false.
   have [TR VR]:=field_50123 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50119%num)
   (@Eref VarOrder.T (50124%num)) (@Eref VarOrder.T (50123%num)) 4 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50124 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50123 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50124 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50123 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50122 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50122%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50122%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50122 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48737%num) (@Eprim_unop VarOrder.T (Uextr 8 8) (@Eref VarOrder.T (48734%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 254 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48737%num) (48734%num) 8 8 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50122.
   rewrite (proj2 (field_50119 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50122%num) (@Eprim_unop VarOrder.T (Uextr 8 8) (@Eref VarOrder.T (50119%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 78 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50122%num) (50119%num) 8 8 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50122.
   rewrite (proj2 (field_50119 view false)) in Value. exact Value.
Qed.
Lemma field_50121 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50121%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50121%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50121 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48736%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (48737%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 255 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48736%num) (48737%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50121.
   rewrite (proj2 (field_50122 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50121%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (50122%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 79 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50121%num) (50122%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50121.
   rewrite (proj2 (field_50122 view false)) in Value. exact Value.
Qed.
Lemma field_50120 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50120%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 55 /\
 Store.acc (identifier second (50120%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50120 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48735%num) (@Emux VarOrder.T (@Eref VarOrder.T (48736%num)) (@Econst VarOrder.T (Fuint 55) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 55) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 256 (erefl true))).
   have [_ Condition]:=field_50121 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48735%num) (48736%num) 55 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50120%num) (@Emux VarOrder.T (@Eref VarOrder.T (50121%num)) (@Econst VarOrder.T (Fuint 55) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 55) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 80 (erefl true))).
   have [_ Condition]:=field_50121 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50120%num) (50121%num) 55 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
Qed.
Lemma field_50057 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50057%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50057%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50057 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48672%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48735%num)) (@Eref VarOrder.T (48734%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 257 (erefl true))).
   have [TL VL]:=field_50120 view true.
   have [TR VR]:=field_50119 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48672%num)
   (@Eref VarOrder.T (48735%num)) (@Eref VarOrder.T (48734%num)) 55 9 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50120 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50119 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50120 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50119 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50057%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50120%num)) (@Eref VarOrder.T (50119%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 81 (erefl true))).
   have [TL VL]:=field_50120 view false.
   have [TR VR]:=field_50119 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50057%num)
   (@Eref VarOrder.T (50120%num)) (@Eref VarOrder.T (50119%num)) 55 9 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50120 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50119 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50120 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50119 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50118 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50118%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50118%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50118 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48733%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 258 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48733%num) (48345%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50118.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50118%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 82 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50118%num) (48390%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50118.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
Qed.
Lemma field_50117 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50117%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 /\
 Store.acc (identifier second (50117%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50117 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48732%num) (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 259 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48732%num) (48345%num) 6 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50117.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 2 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50117%num) (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 83 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50117%num) (48390%num) 6 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50117.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 2 (erefl true)). exact Value.
Qed.
Lemma field_50113 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50113%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 6 /\
 Store.acc (identifier second (50113%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50113 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48728%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48733%num)) (@Eref VarOrder.T (48732%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 260 (erefl true))).
   have [TL VL]:=field_50118 view true.
   have [TR VR]:=field_50117 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48728%num)
   (@Eref VarOrder.T (48733%num)) (@Eref VarOrder.T (48732%num)) 1 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50118 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50117 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50118 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50117 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50113%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50118%num)) (@Eref VarOrder.T (50117%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 84 (erefl true))).
   have [TL VL]:=field_50118 view false.
   have [TR VR]:=field_50117 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50113%num)
   (@Eref VarOrder.T (50118%num)) (@Eref VarOrder.T (50117%num)) 1 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50118 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50117 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50118 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50117 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50116 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50116%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50116%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50116 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48731%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (48728%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 261 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48731%num) (48728%num) 5 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50116.
   rewrite (proj2 (field_50113 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50116%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (50113%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 85 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50116%num) (50113%num) 5 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50116.
   rewrite (proj2 (field_50113 view false)) in Value. exact Value.
Qed.
Lemma field_50115 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50115%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50115%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50115 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48730%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (48731%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 262 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48730%num) (48731%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50115.
   rewrite (proj2 (field_50116 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50115%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (50116%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 86 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50115%num) (50116%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50115.
   rewrite (proj2 (field_50116 view false)) in Value. exact Value.
Qed.
Lemma field_50114 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50114%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 58 /\
 Store.acc (identifier second (50114%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50114 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48729%num) (@Emux VarOrder.T (@Eref VarOrder.T (48730%num)) (@Econst VarOrder.T (Fuint 58) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 58) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 263 (erefl true))).
   have [_ Condition]:=field_50115 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48729%num) (48730%num) 58 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50114%num) (@Emux VarOrder.T (@Eref VarOrder.T (50115%num)) (@Econst VarOrder.T (Fuint 58) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 58) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 87 (erefl true))).
   have [_ Condition]:=field_50115 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50114%num) (50115%num) 58 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
Qed.
Lemma field_50055 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50055%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50055%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50055 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48670%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48729%num)) (@Eref VarOrder.T (48728%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 264 (erefl true))).
   have [TL VL]:=field_50114 view true.
   have [TR VR]:=field_50113 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48670%num)
   (@Eref VarOrder.T (48729%num)) (@Eref VarOrder.T (48728%num)) 58 6 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50114 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50113 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50114 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50113 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50055%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50114%num)) (@Eref VarOrder.T (50113%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 88 (erefl true))).
   have [TL VL]:=field_50114 view false.
   have [TR VR]:=field_50113 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50055%num)
   (@Eref VarOrder.T (50114%num)) (@Eref VarOrder.T (50113%num)) 58 6 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50114 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50113 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50114 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50113 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50112 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50112%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50112%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50112 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48727%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 265 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48727%num) (48345%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50112.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50112%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 89 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50112%num) (48390%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50112.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
Qed.
Lemma field_50111 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50111%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 /\
 Store.acc (identifier second (50111%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50111 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48726%num) (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 266 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48726%num) (48345%num) 6 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50111.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 2 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50111%num) (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 90 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50111%num) (48390%num) 6 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50111.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 2 (erefl true)). exact Value.
Qed.
Lemma field_50110 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50110%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 6 /\
 Store.acc (identifier second (50110%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50110 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48725%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48727%num)) (@Eref VarOrder.T (48726%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 267 (erefl true))).
   have [TL VL]:=field_50112 view true.
   have [TR VR]:=field_50111 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48725%num)
   (@Eref VarOrder.T (48727%num)) (@Eref VarOrder.T (48726%num)) 1 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50112 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50111 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50112 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50111 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50110%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50112%num)) (@Eref VarOrder.T (50111%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 91 (erefl true))).
   have [TL VL]:=field_50112 view false.
   have [TR VR]:=field_50111 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50110%num)
   (@Eref VarOrder.T (50112%num)) (@Eref VarOrder.T (50111%num)) 1 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50112 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50111 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50112 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50111 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50106 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50106%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 18 /\
 Store.acc (identifier second (50106%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50106 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48721%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48725%num)) (@Econst VarOrder.T (Fuint 12) [:: false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 268 (erefl true))).
   have [TL VL]:=field_50110 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48721%num)
   (@Eref VarOrder.T (48725%num)) (@Econst VarOrder.T (Fuint 12) [:: false; false; false; false; false; false; false; false; false; false; false; false]) 6 12 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50110 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false; false; false; false; false; false; false; false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50110 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50106%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50110%num)) (@Econst VarOrder.T (Fuint 12) [:: false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 92 (erefl true))).
   have [TL VL]:=field_50110 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50106%num)
   (@Eref VarOrder.T (50110%num)) (@Econst VarOrder.T (Fuint 12) [:: false; false; false; false; false; false; false; false; false; false; false; false]) 6 12 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50110 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false; false; false; false; false; false; false; false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50110 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50109 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50109%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50109%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50109 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48724%num) (@Eprim_unop VarOrder.T (Uextr 17 17) (@Eref VarOrder.T (48721%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 269 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48724%num) (48721%num) 17 17 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50109.
   rewrite (proj2 (field_50106 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50109%num) (@Eprim_unop VarOrder.T (Uextr 17 17) (@Eref VarOrder.T (50106%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 93 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50109%num) (50106%num) 17 17 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50109.
   rewrite (proj2 (field_50106 view false)) in Value. exact Value.
Qed.
Lemma field_50108 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50108%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50108%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50108 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48723%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (48724%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 270 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48723%num) (48724%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50108.
   rewrite (proj2 (field_50109 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50108%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (50109%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 94 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50108%num) (50109%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50108.
   rewrite (proj2 (field_50109 view false)) in Value. exact Value.
Qed.
Lemma field_50107 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50107%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 46 /\
 Store.acc (identifier second (50107%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50107 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48722%num) (@Emux VarOrder.T (@Eref VarOrder.T (48723%num)) (@Econst VarOrder.T (Fuint 46) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 46) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 271 (erefl true))).
   have [_ Condition]:=field_50108 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48722%num) (48723%num) 46 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50107%num) (@Emux VarOrder.T (@Eref VarOrder.T (50108%num)) (@Econst VarOrder.T (Fuint 46) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 46) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 95 (erefl true))).
   have [_ Condition]:=field_50108 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50107%num) (50108%num) 46 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
Qed.
Lemma field_50053 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50053%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50053%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50053 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48668%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48722%num)) (@Eref VarOrder.T (48721%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 272 (erefl true))).
   have [TL VL]:=field_50107 view true.
   have [TR VR]:=field_50106 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48668%num)
   (@Eref VarOrder.T (48722%num)) (@Eref VarOrder.T (48721%num)) 46 18 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50107 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50106 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50107 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50106 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50053%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50107%num)) (@Eref VarOrder.T (50106%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 96 (erefl true))).
   have [TL VL]:=field_50107 view false.
   have [TR VR]:=field_50106 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50053%num)
   (@Eref VarOrder.T (50107%num)) (@Eref VarOrder.T (50106%num)) 46 18 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50107 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50106 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50107 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50106 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50105 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50105%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50105%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50105 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48720%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 273 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48720%num) (48345%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50105.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50105%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 97 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50105%num) (48390%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50105.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
Qed.
Lemma field_50104 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50104%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 /\
 Store.acc (identifier second (50104%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50104 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48719%num) (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 274 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48719%num) (48345%num) 6 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50104.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 2 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50104%num) (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 98 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50104%num) (48390%num) 6 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50104.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 2 (erefl true)). exact Value.
Qed.
Lemma field_50100 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50100%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 6 /\
 Store.acc (identifier second (50100%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50100 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48715%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48720%num)) (@Eref VarOrder.T (48719%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 275 (erefl true))).
   have [TL VL]:=field_50105 view true.
   have [TR VR]:=field_50104 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48715%num)
   (@Eref VarOrder.T (48720%num)) (@Eref VarOrder.T (48719%num)) 1 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50105 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50104 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50105 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50104 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50100%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50105%num)) (@Eref VarOrder.T (50104%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 99 (erefl true))).
   have [TL VL]:=field_50105 view false.
   have [TR VR]:=field_50104 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50100%num)
   (@Eref VarOrder.T (50105%num)) (@Eref VarOrder.T (50104%num)) 1 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50105 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50104 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50105 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50104 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50103 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50103%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50103%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50103 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48718%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (48715%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 276 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48718%num) (48715%num) 5 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50103.
   rewrite (proj2 (field_50100 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50103%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (50100%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 100 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50103%num) (50100%num) 5 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50103.
   rewrite (proj2 (field_50100 view false)) in Value. exact Value.
Qed.
Lemma field_50102 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50102%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50102%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50102 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48717%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (48718%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 277 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48717%num) (48718%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50102.
   rewrite (proj2 (field_50103 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50102%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (50103%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 101 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50102%num) (50103%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50102.
   rewrite (proj2 (field_50103 view false)) in Value. exact Value.
Qed.
Lemma field_50101 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50101%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 58 /\
 Store.acc (identifier second (50101%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50101 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48716%num) (@Emux VarOrder.T (@Eref VarOrder.T (48717%num)) (@Econst VarOrder.T (Fuint 58) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 58) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 278 (erefl true))).
   have [_ Condition]:=field_50102 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48716%num) (48717%num) 58 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50101%num) (@Emux VarOrder.T (@Eref VarOrder.T (50102%num)) (@Econst VarOrder.T (Fuint 58) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 58) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 102 (erefl true))).
   have [_ Condition]:=field_50102 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50101%num) (50102%num) 58 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
Qed.
Lemma field_50051 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50051%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50051%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50051 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48666%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48716%num)) (@Eref VarOrder.T (48715%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 279 (erefl true))).
   have [TL VL]:=field_50101 view true.
   have [TR VR]:=field_50100 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48666%num)
   (@Eref VarOrder.T (48716%num)) (@Eref VarOrder.T (48715%num)) 58 6 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50101 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50100 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50101 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50100 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50051%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50101%num)) (@Eref VarOrder.T (50100%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 103 (erefl true))).
   have [TL VL]:=field_50101 view false.
   have [TR VR]:=field_50100 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50051%num)
   (@Eref VarOrder.T (50101%num)) (@Eref VarOrder.T (50100%num)) 58 6 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50101 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50100 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50101 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50100 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50096 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50096%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50096%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50096 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48711%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 280 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48711%num) (48345%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50096.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50096%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 104 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50096%num) (48390%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50096.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 12 (erefl true)). exact Value.
Qed.
Lemma field_50095 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50095%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50095%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50095 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48710%num) (@Eprim_unop VarOrder.T (Uextr 4 3) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 281 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48710%num) (48345%num) 4 3 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50095.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 4 3 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50095%num) (@Eprim_unop VarOrder.T (Uextr 4 3) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 105 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50095%num) (48390%num) 4 3 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50095.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 4 3 (erefl true)). exact Value.
Qed.
Lemma field_50094 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50094%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50094%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50094 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48709%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48711%num)) (@Eref VarOrder.T (48710%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 282 (erefl true))).
   have [TL VL]:=field_50096 view true.
   have [TR VR]:=field_50095 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48709%num)
   (@Eref VarOrder.T (48711%num)) (@Eref VarOrder.T (48710%num)) 1 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50096 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50095 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50096 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50095 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50094%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50096%num)) (@Eref VarOrder.T (50095%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 106 (erefl true))).
   have [TL VL]:=field_50096 view false.
   have [TR VR]:=field_50095 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50094%num)
   (@Eref VarOrder.T (50096%num)) (@Eref VarOrder.T (50095%num)) 1 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50096 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50095 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50096 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50095 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50093 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50093%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50093%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50093 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48708%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 283 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48708%num) (48345%num) 5 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50093.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 5 5 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50093%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 107 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50093%num) (48390%num) 5 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50093.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 5 5 (erefl true)). exact Value.
Qed.
Lemma field_50092 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50092%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4 /\
 Store.acc (identifier second (50092%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50092 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48707%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48709%num)) (@Eref VarOrder.T (48708%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 284 (erefl true))).
   have [TL VL]:=field_50094 view true.
   have [TR VR]:=field_50093 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48707%num)
   (@Eref VarOrder.T (48709%num)) (@Eref VarOrder.T (48708%num)) 3 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50094 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50093 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50094 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50093 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50092%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50094%num)) (@Eref VarOrder.T (50093%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 108 (erefl true))).
   have [TL VL]:=field_50094 view false.
   have [TR VR]:=field_50093 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50092%num)
   (@Eref VarOrder.T (50094%num)) (@Eref VarOrder.T (50093%num)) 3 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50094 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50093 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50094 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50093 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50099 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50099%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50099%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50099 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48714%num) (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 285 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48714%num) (48345%num) 2 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50099.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 2 2 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50099%num) (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 109 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50099%num) (48390%num) 2 2 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50099.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 2 2 (erefl true)). exact Value.
Qed.
Lemma field_50098 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50098%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50098%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50098 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48713%num) (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 286 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48713%num) (48345%num) 6 6 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50098.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 6 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50098%num) (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 110 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50098%num) (48390%num) 6 6 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50098.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 6 (erefl true)). exact Value.
Qed.
Lemma field_50097 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50097%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50097%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50097 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48712%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48714%num)) (@Eref VarOrder.T (48713%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 287 (erefl true))).
   have [TL VL]:=field_50099 view true.
   have [TR VR]:=field_50098 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48712%num)
   (@Eref VarOrder.T (48714%num)) (@Eref VarOrder.T (48713%num)) 1 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50099 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50098 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50099 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50098 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50097%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50099%num)) (@Eref VarOrder.T (50098%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 111 (erefl true))).
   have [TL VL]:=field_50099 view false.
   have [TR VR]:=field_50098 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50097%num)
   (@Eref VarOrder.T (50099%num)) (@Eref VarOrder.T (50098%num)) 1 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50099 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50098 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50099 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50098 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50091 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50091%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 6 /\
 Store.acc (identifier second (50091%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50091 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48706%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48712%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 288 (erefl true))).
   have [TL VL]:=field_50097 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48706%num)
   (@Eref VarOrder.T (48712%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; false]) 2 4 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50097 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50097 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50091%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50097%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 112 (erefl true))).
   have [TL VL]:=field_50097 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50091%num)
   (@Eref VarOrder.T (50097%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; false]) 2 4 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50097 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50097 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50087 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50087%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 10 /\
 Store.acc (identifier second (50087%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50087 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48702%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48707%num)) (@Eref VarOrder.T (48706%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 289 (erefl true))).
   have [TL VL]:=field_50092 view true.
   have [TR VR]:=field_50091 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48702%num)
   (@Eref VarOrder.T (48707%num)) (@Eref VarOrder.T (48706%num)) 4 6 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50092 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50091 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50092 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50091 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50087%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50092%num)) (@Eref VarOrder.T (50091%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 113 (erefl true))).
   have [TL VL]:=field_50092 view false.
   have [TR VR]:=field_50091 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50087%num)
   (@Eref VarOrder.T (50092%num)) (@Eref VarOrder.T (50091%num)) 4 6 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50092 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50091 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50092 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50091 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50090 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50090%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50090%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50090 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48705%num) (@Eprim_unop VarOrder.T (Uextr 9 9) (@Eref VarOrder.T (48702%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 290 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48705%num) (48702%num) 9 9 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50090.
   rewrite (proj2 (field_50087 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50090%num) (@Eprim_unop VarOrder.T (Uextr 9 9) (@Eref VarOrder.T (50087%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 114 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50090%num) (50087%num) 9 9 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50090.
   rewrite (proj2 (field_50087 view false)) in Value. exact Value.
Qed.
Lemma field_50089 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50089%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50089%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50089 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48704%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (48705%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 291 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48704%num) (48705%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50089.
   rewrite (proj2 (field_50090 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50089%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (50090%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 115 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50089%num) (50090%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50089.
   rewrite (proj2 (field_50090 view false)) in Value. exact Value.
Qed.
Lemma field_50088 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50088%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 54 /\
 Store.acc (identifier second (50088%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50088 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48703%num) (@Emux VarOrder.T (@Eref VarOrder.T (48704%num)) (@Econst VarOrder.T (Fuint 54) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 54) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 292 (erefl true))).
   have [_ Condition]:=field_50089 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48703%num) (48704%num) 54 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50088%num) (@Emux VarOrder.T (@Eref VarOrder.T (50089%num)) (@Econst VarOrder.T (Fuint 54) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 54) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 116 (erefl true))).
   have [_ Condition]:=field_50089 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50088%num) (50089%num) 54 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
Qed.
Lemma field_50049 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50049%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50049%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50049 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48664%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48703%num)) (@Eref VarOrder.T (48702%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 293 (erefl true))).
   have [TL VL]:=field_50088 view true.
   have [TR VR]:=field_50087 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48664%num)
   (@Eref VarOrder.T (48703%num)) (@Eref VarOrder.T (48702%num)) 54 10 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50088 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50087 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50088 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50087 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50049%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50088%num)) (@Eref VarOrder.T (50087%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 117 (erefl true))).
   have [TL VL]:=field_50088 view false.
   have [TR VR]:=field_50087 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50049%num)
   (@Eref VarOrder.T (50088%num)) (@Eref VarOrder.T (50087%num)) 54 10 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50088 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50087 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50088 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50087 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50085 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50085%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4 /\
 Store.acc (identifier second (50085%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50085 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48700%num) (@Eprim_unop VarOrder.T (Uextr 10 7) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 294 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48700%num) (48345%num) 10 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50085.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 10 7 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50085%num) (@Eprim_unop VarOrder.T (Uextr 10 7) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 118 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50085%num) (48390%num) 10 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50085.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 10 7 (erefl true)). exact Value.
Qed.
Lemma field_50084 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50084%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50084%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50084 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48699%num) (@Eprim_unop VarOrder.T (Uextr 12 11) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 295 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48699%num) (48345%num) 12 11 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50084.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 11 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50084%num) (@Eprim_unop VarOrder.T (Uextr 12 11) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 119 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50084%num) (48390%num) 12 11 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50084.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 12 11 (erefl true)). exact Value.
Qed.
Lemma field_50083 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50083%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 6 /\
 Store.acc (identifier second (50083%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50083 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48698%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48700%num)) (@Eref VarOrder.T (48699%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 296 (erefl true))).
   have [TL VL]:=field_50085 view true.
   have [TR VR]:=field_50084 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48698%num)
   (@Eref VarOrder.T (48700%num)) (@Eref VarOrder.T (48699%num)) 4 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50085 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50084 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50085 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50084 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50083%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50085%num)) (@Eref VarOrder.T (50084%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 120 (erefl true))).
   have [TL VL]:=field_50085 view false.
   have [TR VR]:=field_50084 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50083%num)
   (@Eref VarOrder.T (50085%num)) (@Eref VarOrder.T (50084%num)) 4 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50085 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50084 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50085 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50084 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50082 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50082%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50082%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50082 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48697%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 297 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48697%num) (48345%num) 5 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50082.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 5 5 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50082%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 121 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50082%num) (48390%num) 5 5 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50082.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 5 5 (erefl true)). exact Value.
Qed.
Lemma field_50081 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50081%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 7 /\
 Store.acc (identifier second (50081%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50081 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48696%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48698%num)) (@Eref VarOrder.T (48697%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 298 (erefl true))).
   have [TL VL]:=field_50083 view true.
   have [TR VR]:=field_50082 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48696%num)
   (@Eref VarOrder.T (48698%num)) (@Eref VarOrder.T (48697%num)) 6 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50083 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50082 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50083 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50082 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50081%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50083%num)) (@Eref VarOrder.T (50082%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 122 (erefl true))).
   have [TL VL]:=field_50083 view false.
   have [TR VR]:=field_50082 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50081%num)
   (@Eref VarOrder.T (50083%num)) (@Eref VarOrder.T (50082%num)) 6 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50083 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50082 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50083 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50082 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50086 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50086%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50086%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50086 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48701%num) (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 299 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48701%num) (48345%num) 6 6 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50086.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 6 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50086%num) (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 123 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50086%num) (48390%num) 6 6 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50086.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 6 6 (erefl true)). exact Value.
Qed.
Lemma field_50080 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50080%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 /\
 Store.acc (identifier second (50080%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50080 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48695%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48701%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 300 (erefl true))).
   have [TL VL]:=field_50086 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48695%num)
   (@Eref VarOrder.T (48701%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 1 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50086 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50086 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50080%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50086%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 124 (erefl true))).
   have [TL VL]:=field_50086 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50080%num)
   (@Eref VarOrder.T (50086%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) 1 2 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50086 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50086 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50079 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50079%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 10 /\
 Store.acc (identifier second (50079%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50079 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48694%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48696%num)) (@Eref VarOrder.T (48695%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 301 (erefl true))).
   have [TL VL]:=field_50081 view true.
   have [TR VR]:=field_50080 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48694%num)
   (@Eref VarOrder.T (48696%num)) (@Eref VarOrder.T (48695%num)) 7 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50081 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50080 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50081 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50080 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50079%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50081%num)) (@Eref VarOrder.T (50080%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 125 (erefl true))).
   have [TL VL]:=field_50081 view false.
   have [TR VR]:=field_50080 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50079%num)
   (@Eref VarOrder.T (50081%num)) (@Eref VarOrder.T (50080%num)) 7 3 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50081 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50080 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50081 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50080 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50047 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50047%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50047%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50047 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48662%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 54) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48694%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 302 (erefl true))).
   have [TR VR]:=field_50079 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48662%num)
   (@Econst VarOrder.T (Fuint 54) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (48694%num)) 54 10 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50079 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50079 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50047%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 54) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50079%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 126 (erefl true))).
   have [TR VR]:=field_50079 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50047%num)
   (@Econst VarOrder.T (Fuint 54) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (50079%num)) 54 10 ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50079 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(reflexivity) ltac:(exact TR) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50079 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50252 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50252%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 12 /\
 Store.acc (identifier second (50252%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50252 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48867%num) (@Eprim_unop VarOrder.T (Uextr 31 20) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 303 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48867%num) (48345%num) 31 20 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50252.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 31 20 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50252%num) (@Eprim_unop VarOrder.T (Uextr 31 20) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 127 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50252%num) (48390%num) 31 20 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50252.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 31 20 (erefl true)). exact Value.
Qed.
Lemma field_50255 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50255%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50255%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50255 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48870%num) (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (48867%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 304 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48870%num) (48867%num) 11 11 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50255.
   rewrite (proj2 (field_50252 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50255%num) (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (50252%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 128 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50255%num) (50252%num) 11 11 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50255.
   rewrite (proj2 (field_50252 view false)) in Value. exact Value.
Qed.
Lemma field_50254 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50254%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50254%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50254 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48869%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (48870%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 305 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48869%num) (48870%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50254.
   rewrite (proj2 (field_50255 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50254%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (50255%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 129 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50254%num) (50255%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50254.
   rewrite (proj2 (field_50255 view false)) in Value. exact Value.
Qed.
Lemma field_50253 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50253%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 52 /\
 Store.acc (identifier second (50253%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50253 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48868%num) (@Emux VarOrder.T (@Eref VarOrder.T (48869%num)) (@Econst VarOrder.T (Fuint 52) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 52) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 306 (erefl true))).
   have [_ Condition]:=field_50254 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48868%num) (48869%num) 52 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50253%num) (@Emux VarOrder.T (@Eref VarOrder.T (50254%num)) (@Econst VarOrder.T (Fuint 52) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 52) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 130 (erefl true))).
   have [_ Condition]:=field_50254 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50253%num) (50254%num) 52 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
Qed.
Lemma field_50211 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50211%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50211%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50211 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48826%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48868%num)) (@Eref VarOrder.T (48867%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 307 (erefl true))).
   have [TL VL]:=field_50253 view true.
   have [TR VR]:=field_50252 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48826%num)
   (@Eref VarOrder.T (48868%num)) (@Eref VarOrder.T (48867%num)) 52 12 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50253 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50252 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50253 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50252 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50211%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50253%num)) (@Eref VarOrder.T (50252%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 131 (erefl true))).
   have [TL VL]:=field_50253 view false.
   have [TR VR]:=field_50252 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50211%num)
   (@Eref VarOrder.T (50253%num)) (@Eref VarOrder.T (50252%num)) 52 12 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50253 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50252 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50253 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50252 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50251 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50251%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 7 /\
 Store.acc (identifier second (50251%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50251 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48866%num) (@Eprim_unop VarOrder.T (Uextr 31 25) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 308 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48866%num) (48345%num) 31 25 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50251.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 31 25 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50251%num) (@Eprim_unop VarOrder.T (Uextr 31 25) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 132 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50251%num) (48390%num) 31 25 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50251.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 31 25 (erefl true)). exact Value.
Qed.
Lemma field_50250 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50250%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 /\
 Store.acc (identifier second (50250%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50250 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48865%num) (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 309 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48865%num) (48345%num) 11 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50250.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 7 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50250%num) (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 133 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50250%num) (48390%num) 11 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50250.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 7 (erefl true)). exact Value.
Qed.
Lemma field_50246 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50246%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 12 /\
 Store.acc (identifier second (50246%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50246 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48861%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48866%num)) (@Eref VarOrder.T (48865%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 310 (erefl true))).
   have [TL VL]:=field_50251 view true.
   have [TR VR]:=field_50250 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48861%num)
   (@Eref VarOrder.T (48866%num)) (@Eref VarOrder.T (48865%num)) 7 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50251 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50250 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50251 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50250 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50246%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50251%num)) (@Eref VarOrder.T (50250%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 134 (erefl true))).
   have [TL VL]:=field_50251 view false.
   have [TR VR]:=field_50250 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50246%num)
   (@Eref VarOrder.T (50251%num)) (@Eref VarOrder.T (50250%num)) 7 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50251 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50250 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50251 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50250 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50249 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50249%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50249%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50249 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48864%num) (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (48861%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 311 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48864%num) (48861%num) 11 11 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50249.
   rewrite (proj2 (field_50246 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50249%num) (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (50246%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 135 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50249%num) (50246%num) 11 11 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50249.
   rewrite (proj2 (field_50246 view false)) in Value. exact Value.
Qed.
Lemma field_50248 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50248%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50248%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50248 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48863%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (48864%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 312 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48863%num) (48864%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50248.
   rewrite (proj2 (field_50249 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50248%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (50249%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 136 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50248%num) (50249%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50248.
   rewrite (proj2 (field_50249 view false)) in Value. exact Value.
Qed.
Lemma field_50247 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50247%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 52 /\
 Store.acc (identifier second (50247%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50247 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48862%num) (@Emux VarOrder.T (@Eref VarOrder.T (48863%num)) (@Econst VarOrder.T (Fuint 52) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 52) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 313 (erefl true))).
   have [_ Condition]:=field_50248 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48862%num) (48863%num) 52 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50247%num) (@Emux VarOrder.T (@Eref VarOrder.T (50248%num)) (@Econst VarOrder.T (Fuint 52) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 52) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 137 (erefl true))).
   have [_ Condition]:=field_50248 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50247%num) (50248%num) 52 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
Qed.
Lemma field_50209 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50209%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50209%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50209 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48824%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48862%num)) (@Eref VarOrder.T (48861%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 314 (erefl true))).
   have [TL VL]:=field_50247 view true.
   have [TR VR]:=field_50246 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48824%num)
   (@Eref VarOrder.T (48862%num)) (@Eref VarOrder.T (48861%num)) 52 12 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50247 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50246 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50247 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50246 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50209%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50247%num)) (@Eref VarOrder.T (50246%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 138 (erefl true))).
   have [TL VL]:=field_50247 view false.
   have [TR VR]:=field_50246 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50209%num)
   (@Eref VarOrder.T (50247%num)) (@Eref VarOrder.T (50246%num)) 52 12 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50247 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50246 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50247 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50246 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50245 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50245%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 7 /\
 Store.acc (identifier second (50245%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50245 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48860%num) (@Eprim_unop VarOrder.T (Uextr 31 25) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 315 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48860%num) (48345%num) 31 25 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50245.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 31 25 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50245%num) (@Eprim_unop VarOrder.T (Uextr 31 25) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 139 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50245%num) (48390%num) 31 25 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50245.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 31 25 (erefl true)). exact Value.
Qed.
Lemma field_50244 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50244%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 /\
 Store.acc (identifier second (50244%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50244 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48859%num) (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 316 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48859%num) (48345%num) 11 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50244.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 7 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50244%num) (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 140 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50244%num) (48390%num) 11 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50244.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 7 (erefl true)). exact Value.
Qed.
Lemma field_50240 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50240%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 12 /\
 Store.acc (identifier second (50240%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50240 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48855%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48860%num)) (@Eref VarOrder.T (48859%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 317 (erefl true))).
   have [TL VL]:=field_50245 view true.
   have [TR VR]:=field_50244 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48855%num)
   (@Eref VarOrder.T (48860%num)) (@Eref VarOrder.T (48859%num)) 7 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50245 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50244 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50245 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50244 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50240%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50245%num)) (@Eref VarOrder.T (50244%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 141 (erefl true))).
   have [TL VL]:=field_50245 view false.
   have [TR VR]:=field_50244 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50240%num)
   (@Eref VarOrder.T (50245%num)) (@Eref VarOrder.T (50244%num)) 7 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50245 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50244 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50245 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50244 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50243 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50243%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50243%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50243 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48858%num) (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (48855%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 318 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48858%num) (48855%num) 11 11 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50243.
   rewrite (proj2 (field_50240 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50243%num) (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (50240%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 142 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50243%num) (50240%num) 11 11 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50243.
   rewrite (proj2 (field_50240 view false)) in Value. exact Value.
Qed.
Lemma field_50242 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50242%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50242%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50242 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48857%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (48858%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 319 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48857%num) (48858%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50242.
   rewrite (proj2 (field_50243 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50242%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (50243%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 143 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50242%num) (50243%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50242.
   rewrite (proj2 (field_50243 view false)) in Value. exact Value.
Qed.
Lemma field_50241 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50241%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 52 /\
 Store.acc (identifier second (50241%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50241 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48856%num) (@Emux VarOrder.T (@Eref VarOrder.T (48857%num)) (@Econst VarOrder.T (Fuint 52) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 52) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 320 (erefl true))).
   have [_ Condition]:=field_50242 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48856%num) (48857%num) 52 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50241%num) (@Emux VarOrder.T (@Eref VarOrder.T (50242%num)) (@Econst VarOrder.T (Fuint 52) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 52) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 144 (erefl true))).
   have [_ Condition]:=field_50242 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50241%num) (50242%num) 52 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
Qed.
Lemma field_50207 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50207%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50207%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50207 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48822%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48856%num)) (@Eref VarOrder.T (48855%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 321 (erefl true))).
   have [TL VL]:=field_50241 view true.
   have [TR VR]:=field_50240 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48822%num)
   (@Eref VarOrder.T (48856%num)) (@Eref VarOrder.T (48855%num)) 52 12 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50241 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50240 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50241 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50240 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50207%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50241%num)) (@Eref VarOrder.T (50240%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 145 (erefl true))).
   have [TL VL]:=field_50241 view false.
   have [TR VR]:=field_50240 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50207%num)
   (@Eref VarOrder.T (50241%num)) (@Eref VarOrder.T (50240%num)) 52 12 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50241 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50240 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50241 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50240 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50238 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50238%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50238%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50238 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48853%num) (@Eprim_unop VarOrder.T (Uextr 31 31) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 322 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48853%num) (48345%num) 31 31 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50238.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 31 31 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50238%num) (@Eprim_unop VarOrder.T (Uextr 31 31) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 146 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50238%num) (48390%num) 31 31 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50238.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 31 31 (erefl true)). exact Value.
Qed.
Lemma field_50237 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50237%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50237%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50237 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48852%num) (@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 323 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48852%num) (48345%num) 7 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50237.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 7 7 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50237%num) (@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 147 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50237%num) (48390%num) 7 7 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50237.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 7 7 (erefl true)). exact Value.
Qed.
Lemma field_50236 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50236%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2 /\
 Store.acc (identifier second (50236%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50236 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48851%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48853%num)) (@Eref VarOrder.T (48852%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 324 (erefl true))).
   have [TL VL]:=field_50238 view true.
   have [TR VR]:=field_50237 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48851%num)
   (@Eref VarOrder.T (48853%num)) (@Eref VarOrder.T (48852%num)) 1 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50238 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50237 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50238 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50237 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50236%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50238%num)) (@Eref VarOrder.T (50237%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 148 (erefl true))).
   have [TL VL]:=field_50238 view false.
   have [TR VR]:=field_50237 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50236%num)
   (@Eref VarOrder.T (50238%num)) (@Eref VarOrder.T (50237%num)) 1 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50238 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50237 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50238 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50237 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50235 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50235%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 6 /\
 Store.acc (identifier second (50235%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50235 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48850%num) (@Eprim_unop VarOrder.T (Uextr 30 25) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 325 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48850%num) (48345%num) 30 25 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50235.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 30 25 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50235%num) (@Eprim_unop VarOrder.T (Uextr 30 25) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 149 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50235%num) (48390%num) 30 25 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50235.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 30 25 (erefl true)). exact Value.
Qed.
Lemma field_50234 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50234%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 8 /\
 Store.acc (identifier second (50234%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50234 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48849%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48851%num)) (@Eref VarOrder.T (48850%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 326 (erefl true))).
   have [TL VL]:=field_50236 view true.
   have [TR VR]:=field_50235 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48849%num)
   (@Eref VarOrder.T (48851%num)) (@Eref VarOrder.T (48850%num)) 2 6 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50236 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50235 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50236 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50235 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50234%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50236%num)) (@Eref VarOrder.T (50235%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 150 (erefl true))).
   have [TL VL]:=field_50236 view false.
   have [TR VR]:=field_50235 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50234%num)
   (@Eref VarOrder.T (50236%num)) (@Eref VarOrder.T (50235%num)) 2 6 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50236 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50235 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50236 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50235 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50239 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50239%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4 /\
 Store.acc (identifier second (50239%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50239 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48854%num) (@Eprim_unop VarOrder.T (Uextr 11 8) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 327 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48854%num) (48345%num) 11 8 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50239.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 8 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50239%num) (@Eprim_unop VarOrder.T (Uextr 11 8) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 151 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50239%num) (48390%num) 11 8 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50239.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 11 8 (erefl true)). exact Value.
Qed.
Lemma field_50233 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50233%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 /\
 Store.acc (identifier second (50233%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50233 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48848%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48854%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 328 (erefl true))).
   have [TL VL]:=field_50239 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48848%num)
   (@Eref VarOrder.T (48854%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) 4 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50239 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50239 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50233%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50239%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 152 (erefl true))).
   have [TL VL]:=field_50239 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50233%num)
   (@Eref VarOrder.T (50239%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) 4 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50239 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50239 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50229 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50229%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 13 /\
 Store.acc (identifier second (50229%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50229 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48844%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48849%num)) (@Eref VarOrder.T (48848%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 329 (erefl true))).
   have [TL VL]:=field_50234 view true.
   have [TR VR]:=field_50233 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48844%num)
   (@Eref VarOrder.T (48849%num)) (@Eref VarOrder.T (48848%num)) 8 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50234 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50233 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50234 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50233 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50229%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50234%num)) (@Eref VarOrder.T (50233%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 153 (erefl true))).
   have [TL VL]:=field_50234 view false.
   have [TR VR]:=field_50233 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50229%num)
   (@Eref VarOrder.T (50234%num)) (@Eref VarOrder.T (50233%num)) 8 5 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50234 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50233 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50234 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50233 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50232 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50232%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50232%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50232 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48847%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (48844%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 330 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48847%num) (48844%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50232.
   rewrite (proj2 (field_50229 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50232%num) (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (50229%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 154 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50232%num) (50229%num) 12 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50232.
   rewrite (proj2 (field_50229 view false)) in Value. exact Value.
Qed.
Lemma field_50231 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50231%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50231%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50231 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48846%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (48847%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 331 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48846%num) (48847%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50231.
   rewrite (proj2 (field_50232 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50231%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (50232%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 155 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50231%num) (50232%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50231.
   rewrite (proj2 (field_50232 view false)) in Value. exact Value.
Qed.
Lemma field_50230 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50230%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 51 /\
 Store.acc (identifier second (50230%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50230 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48845%num) (@Emux VarOrder.T (@Eref VarOrder.T (48846%num)) (@Econst VarOrder.T (Fuint 51) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 51) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 332 (erefl true))).
   have [_ Condition]:=field_50231 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48845%num) (48846%num) 51 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50230%num) (@Emux VarOrder.T (@Eref VarOrder.T (50231%num)) (@Econst VarOrder.T (Fuint 51) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 51) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 156 (erefl true))).
   have [_ Condition]:=field_50231 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50230%num) (50231%num) 51 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
Qed.
Lemma field_50205 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50205%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50205%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50205 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48820%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48845%num)) (@Eref VarOrder.T (48844%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 333 (erefl true))).
   have [TL VL]:=field_50230 view true.
   have [TR VR]:=field_50229 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48820%num)
   (@Eref VarOrder.T (48845%num)) (@Eref VarOrder.T (48844%num)) 51 13 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50230 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50229 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50230 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50229 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50205%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50230%num)) (@Eref VarOrder.T (50229%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 157 (erefl true))).
   have [TL VL]:=field_50230 view false.
   have [TR VR]:=field_50229 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50205%num)
   (@Eref VarOrder.T (50230%num)) (@Eref VarOrder.T (50229%num)) 51 13 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50230 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50229 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50230 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50229 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50228 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50228%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 20 /\
 Store.acc (identifier second (50228%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50228 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48843%num) (@Eprim_unop VarOrder.T (Uextr 31 12) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 334 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48843%num) (48345%num) 31 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50228.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 31 12 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50228%num) (@Eprim_unop VarOrder.T (Uextr 31 12) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 158 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50228%num) (48390%num) 31 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50228.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 31 12 (erefl true)). exact Value.
Qed.
Lemma field_50224 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50224%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32 /\
 Store.acc (identifier second (50224%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50224 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48839%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48843%num)) (@Econst VarOrder.T (Fuint 12) [:: false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 335 (erefl true))).
   have [TL VL]:=field_50228 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48839%num)
   (@Eref VarOrder.T (48843%num)) (@Econst VarOrder.T (Fuint 12) [:: false; false; false; false; false; false; false; false; false; false; false; false]) 20 12 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50228 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false; false; false; false; false; false; false; false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50228 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50224%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50228%num)) (@Econst VarOrder.T (Fuint 12) [:: false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 159 (erefl true))).
   have [TL VL]:=field_50228 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50224%num)
   (@Eref VarOrder.T (50228%num)) (@Econst VarOrder.T (Fuint 12) [:: false; false; false; false; false; false; false; false; false; false; false; false]) 20 12 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50228 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false; false; false; false; false; false; false; false; false; false; false; false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50228 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50227 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50227%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50227%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50227 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48842%num) (@Eprim_unop VarOrder.T (Uextr 31 31) (@Eref VarOrder.T (48839%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 336 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48842%num) (48839%num) 31 31 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50227.
   rewrite (proj2 (field_50224 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50227%num) (@Eprim_unop VarOrder.T (Uextr 31 31) (@Eref VarOrder.T (50224%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 160 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50227%num) (50224%num) 31 31 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50227.
   rewrite (proj2 (field_50224 view false)) in Value. exact Value.
Qed.
Lemma field_50226 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50226%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50226%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50226 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48841%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (48842%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 337 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48841%num) (48842%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50226.
   rewrite (proj2 (field_50227 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50226%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (50227%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 161 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50226%num) (50227%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50226.
   rewrite (proj2 (field_50227 view false)) in Value. exact Value.
Qed.
Lemma field_50225 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50225%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32 /\
 Store.acc (identifier second (50225%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50225 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48840%num) (@Emux VarOrder.T (@Eref VarOrder.T (48841%num)) (@Econst VarOrder.T (Fuint 32) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 32) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 338 (erefl true))).
   have [_ Condition]:=field_50226 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48840%num) (48841%num) 32 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50225%num) (@Emux VarOrder.T (@Eref VarOrder.T (50226%num)) (@Econst VarOrder.T (Fuint 32) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 32) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 162 (erefl true))).
   have [_ Condition]:=field_50226 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50225%num) (50226%num) 32 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
Qed.
Lemma field_50203 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50203%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50203%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50203 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48818%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48840%num)) (@Eref VarOrder.T (48839%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 339 (erefl true))).
   have [TL VL]:=field_50225 view true.
   have [TR VR]:=field_50224 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48818%num)
   (@Eref VarOrder.T (48840%num)) (@Eref VarOrder.T (48839%num)) 32 32 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50225 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50224 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50225 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50224 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50203%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50225%num)) (@Eref VarOrder.T (50224%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 163 (erefl true))).
   have [TL VL]:=field_50225 view false.
   have [TR VR]:=field_50224 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50203%num)
   (@Eref VarOrder.T (50225%num)) (@Eref VarOrder.T (50224%num)) 32 32 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50225 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50224 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50225 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50224 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50222 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50222%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50222%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50222 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48837%num) (@Eprim_unop VarOrder.T (Uextr 31 31) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 340 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48837%num) (48345%num) 31 31 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50222.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 31 31 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50222%num) (@Eprim_unop VarOrder.T (Uextr 31 31) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 164 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50222%num) (48390%num) 31 31 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50222.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 31 31 (erefl true)). exact Value.
Qed.
Lemma field_50221 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50221%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 8 /\
 Store.acc (identifier second (50221%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50221 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48836%num) (@Eprim_unop VarOrder.T (Uextr 19 12) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 341 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48836%num) (48345%num) 19 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50221.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 19 12 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50221%num) (@Eprim_unop VarOrder.T (Uextr 19 12) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 165 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50221%num) (48390%num) 19 12 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50221.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 19 12 (erefl true)). exact Value.
Qed.
Lemma field_50220 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50220%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 9 /\
 Store.acc (identifier second (50220%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50220 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48835%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48837%num)) (@Eref VarOrder.T (48836%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 342 (erefl true))).
   have [TL VL]:=field_50222 view true.
   have [TR VR]:=field_50221 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48835%num)
   (@Eref VarOrder.T (48837%num)) (@Eref VarOrder.T (48836%num)) 1 8 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50222 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50221 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50222 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50221 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50220%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50222%num)) (@Eref VarOrder.T (50221%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 166 (erefl true))).
   have [TL VL]:=field_50222 view false.
   have [TR VR]:=field_50221 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50220%num)
   (@Eref VarOrder.T (50222%num)) (@Eref VarOrder.T (50221%num)) 1 8 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50222 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50221 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50222 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50221 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50219 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50219%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50219%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50219 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48834%num) (@Eprim_unop VarOrder.T (Uextr 20 20) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 343 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48834%num) (48345%num) 20 20 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50219.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 20 20 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50219%num) (@Eprim_unop VarOrder.T (Uextr 20 20) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 167 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50219%num) (48390%num) 20 20 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50219.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 20 20 (erefl true)). exact Value.
Qed.
Lemma field_50218 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50218%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 10 /\
 Store.acc (identifier second (50218%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50218 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48833%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48835%num)) (@Eref VarOrder.T (48834%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 344 (erefl true))).
   have [TL VL]:=field_50220 view true.
   have [TR VR]:=field_50219 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48833%num)
   (@Eref VarOrder.T (48835%num)) (@Eref VarOrder.T (48834%num)) 9 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50220 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50219 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50220 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50219 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50218%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50220%num)) (@Eref VarOrder.T (50219%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 168 (erefl true))).
   have [TL VL]:=field_50220 view false.
   have [TR VR]:=field_50219 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50218%num)
   (@Eref VarOrder.T (50220%num)) (@Eref VarOrder.T (50219%num)) 9 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50220 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50219 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50220 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50219 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50223 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50223%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 10 /\
 Store.acc (identifier second (50223%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50223 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48838%num) (@Eprim_unop VarOrder.T (Uextr 30 21) (@Eref VarOrder.T (48345%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 345 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48838%num) (48345%num) 30 21 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50223.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 30 21 (erefl true)). exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50223%num) (@Eprim_unop VarOrder.T (Uextr 30 21) (@Eref VarOrder.T (48390%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 169 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50223%num) (48390%num) 30 21 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50223.
   unfold instruction_word. rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 30 21 (erefl true)). exact Value.
Qed.
Lemma field_50217 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50217%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 11 /\
 Store.acc (identifier second (50217%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50217 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48832%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48838%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 346 (erefl true))).
   have [TL VL]:=field_50223 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48832%num)
   (@Eref VarOrder.T (48838%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) 10 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50223 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50223 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50217%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50223%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 170 (erefl true))).
   have [TL VL]:=field_50223 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50217%num)
   (@Eref VarOrder.T (50223%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) 10 1 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50223 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) ([:: false])
   (erefl true) (erefl true) ltac:(exact TL) ltac:(reflexivity) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(reflexivity) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50223 _) ltac:(reflexivity) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50213 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50213%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 21 /\
 Store.acc (identifier second (50213%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50213 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48828%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48833%num)) (@Eref VarOrder.T (48832%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 347 (erefl true))).
   have [TL VL]:=field_50218 view true.
   have [TR VR]:=field_50217 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48828%num)
   (@Eref VarOrder.T (48833%num)) (@Eref VarOrder.T (48832%num)) 10 11 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50218 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50217 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50218 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50217 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50213%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50218%num)) (@Eref VarOrder.T (50217%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 171 (erefl true))).
   have [TL VL]:=field_50218 view false.
   have [TR VR]:=field_50217 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50213%num)
   (@Eref VarOrder.T (50218%num)) (@Eref VarOrder.T (50217%num)) 10 11 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50218 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50217 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50218 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50217 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Lemma field_50216 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50216%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50216%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50216 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48831%num) (@Eprim_unop VarOrder.T (Uextr 20 20) (@Eref VarOrder.T (48828%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 348 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48831%num) (48828%num) 20 20 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50216.
   rewrite (proj2 (field_50213 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50216%num) (@Eprim_unop VarOrder.T (Uextr 20 20) (@Eref VarOrder.T (50213%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 172 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50216%num) (50213%num) 20 20 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50216.
   rewrite (proj2 (field_50213 view false)) in Value. exact Value.
Qed.
Lemma field_50215 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50215%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 Store.acc (identifier second (50215%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50215 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48830%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (48831%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 349 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48830%num) (48831%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50215.
   rewrite (proj2 (field_50216 view true)) in Value. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50215%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (50216%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 173 (erefl true))).
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50215%num) (50216%num) 0 0 Equation.
   split; first exact Typed. unfold DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50215.
   rewrite (proj2 (field_50216 view false)) in Value. exact Value.
Qed.
Lemma field_50214 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50214%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 43 /\
 Store.acc (identifier second (50214%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50214 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48829%num) (@Emux VarOrder.T (@Eref VarOrder.T (48830%num)) (@Econst VarOrder.T (Fuint 43) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 43) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 350 (erefl true))).
   have [_ Condition]:=field_50215 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48829%num) (48830%num) 43 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50214%num) (@Emux VarOrder.T (@Eref VarOrder.T (50215%num)) (@Econst VarOrder.T (Fuint 43) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 43) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 174 (erefl true))).
   have [_ Condition]:=field_50215 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50214%num) (50215%num) 43 ([:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) ([:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(reflexivity) ltac:(reflexivity) Equation.
   rewrite Condition in Value. split; first exact Typed. exact Value.
Qed.
Lemma field_50201 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50201%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (identifier second (50201%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50201 (instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (48816%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (48829%num)) (@Eref VarOrder.T (48828%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 351 (erefl true))).
   have [TL VL]:=field_50214 view true.
   have [TR VR]:=field_50213 view true.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48816%num)
   (@Eref VarOrder.T (48829%num)) (@Eref VarOrder.T (48828%num)) 43 21 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50214 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50213 (instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50214 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50213 _) Equation.
   split; first exact Typed. exact Value.
 - have Equation:=DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.node_equation view (50201%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50214%num)) (@Eref VarOrder.T (50213%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediatePayloadNodes.DUTImmediatePayloadNodes.all_nodes 175 (erefl true))).
   have [TL VL]:=field_50214 view false.
   have [TR VR]:=field_50213 view false.
   have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50201%num)
   (@Eref VarOrder.T (50214%num)) (@Eref VarOrder.T (50213%num)) 43 21 (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50214 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50213 (instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (erefl true) (erefl true) ltac:(exact TL) ltac:(exact TR) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VL) ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref; exact VR) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50214 _) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50213 _) Equation.
   split; first exact Typed. exact Value.
Qed.
Print Assumptions field_50211.
Print Assumptions field_50209.
Print Assumptions field_50207.
Print Assumptions field_50205.
Print Assumptions field_50203.
Print Assumptions field_50201.
Print Assumptions field_50075.
Print Assumptions field_50073.
Print Assumptions field_50071.
Print Assumptions field_50069.
Print Assumptions field_50067.
Print Assumptions field_50065.
Print Assumptions field_50063.
Print Assumptions field_50061.
Print Assumptions field_50059.
Print Assumptions field_50057.
Print Assumptions field_50055.
Print Assumptions field_50053.
Print Assumptions field_50051.
Print Assumptions field_50049.
Print Assumptions field_50047.
End DUTImmediatePayloadFields.
