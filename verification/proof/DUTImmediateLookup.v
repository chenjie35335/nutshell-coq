From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import DUTImmediateLookupNodes DUTImmediatePayloadFields DUTRVCImmediateBitPatterns DUTRVCImmediatePriorityTypes DUTClassBitPatternTags DUTRawRegisterSource ImmediateLookupNodeSemantics DecoderMaskSemantics OperandMaskedNode OperandOrNode.
Module DUTImmediateLookup.
Definition identifier (second:bool) (first:VarOrder.T) := if second then if N.eqb first 49900 then (48514%num) else N.sub first 1385 else first.
Definition guard_50077 second store := (zext (5-5) [:: false; false; false; false; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50077 second store : bits := [::guard_50077 second store].
Lemma field_50077 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50077%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50077%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50077 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48692%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 70 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48692%num) (48693%num) 5 5 [:: false; false; false; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48692%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50077%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 0 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50077%num) (50078%num) 5 5 [:: false; false; false; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50077%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50045 second store : bits := (if guard_50077 second store then LoCircuit.LoCircuit.fit (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false] else zeros 64).
Lemma field_50045 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50045%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50045%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50045 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48660%num) (@Emux VarOrder.T (@Eref VarOrder.T (48692%num)) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 71 (erefl true))).
   have [TG VG]:=field_50077 view true.
   unfold value_50077 in VG.
   have [Typed Value]:=ImmediateLookupNodeSemantics.ImmediateLookupNodeSemantics.literal_mask64 choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48660%num) (48692%num) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false] _ Logic.eq_refl VG Equation.
   exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50045%num) (@Emux VarOrder.T (@Eref VarOrder.T (50077%num)) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 1 (erefl true))).
   have [TG VG]:=field_50077 view false.
   unfold value_50077 in VG.
   have [Typed Value]:=ImmediateLookupNodeSemantics.ImmediateLookupNodeSemantics.literal_mask64 choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50045%num) (50077%num) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false] _ Logic.eq_refl VG Equation.
   exact (conj Typed Value).
Qed.
Definition guard_50076 second store := (zext (5-1) [:: false] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50076 second store : bits := [::guard_50076 second store].
Lemma field_50076 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50076%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50076%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50076 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48691%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 72 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48691%num) (48693%num) 5 1 [:: false] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48691%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50076%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 2 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50076%num) (50078%num) 5 1 [:: false] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50076%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50044 second store : bits := OperandForwardMux.operand_mask64 (guard_50076 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50075 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50044 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50044%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50044%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50044 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48659%num) (@Emux VarOrder.T (@Eref VarOrder.T (48691%num)) (@Eref VarOrder.T (48690%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 73 (erefl true))).
   have [TG VG]:=field_50076 view true.
   unfold value_50076 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50075 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48659%num) (48691%num) (48690%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50044%num) (@Emux VarOrder.T (@Eref VarOrder.T (50076%num)) (@Eref VarOrder.T (50075%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 3 (erefl true))).
   have [TG VG]:=field_50076 view false.
   unfold value_50076 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50075 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50044%num) (50076%num) (50075%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50043 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50045 second store) (value_50044 second store)).
Lemma field_50043 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50043%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50043%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50043 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48658%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48660%num)) (@Eref VarOrder.T (48659%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 74 (erefl true))).
   have [TL VL]:=field_50045 view true.
   have [TR VR]:=field_50044 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48658%num) (48660%num) (48659%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50043%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50045%num)) (@Eref VarOrder.T (50044%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 4 (erefl true))).
   have [TL VL]:=field_50045 view false.
   have [TR VR]:=field_50044 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50043%num) (50045%num) (50044%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50074 second store := (zext (5-1) [:: true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50074 second store : bits := [::guard_50074 second store].
Lemma field_50074 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50074%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50074%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50074 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48689%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 75 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48689%num) (48693%num) 5 1 [:: true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48689%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50074%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 5 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50074%num) (50078%num) 5 1 [:: true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50074%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50042 second store : bits := OperandForwardMux.operand_mask64 (guard_50074 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50073 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50042 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50042%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50042%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50042 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48657%num) (@Emux VarOrder.T (@Eref VarOrder.T (48689%num)) (@Eref VarOrder.T (48688%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 76 (erefl true))).
   have [TG VG]:=field_50074 view true.
   unfold value_50074 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50073 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48657%num) (48689%num) (48688%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50042%num) (@Emux VarOrder.T (@Eref VarOrder.T (50074%num)) (@Eref VarOrder.T (50073%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 6 (erefl true))).
   have [TG VG]:=field_50074 view false.
   unfold value_50074 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50073 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50042%num) (50074%num) (50073%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50041 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50043 second store) (value_50042 second store)).
Lemma field_50041 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50041%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50041%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50041 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48656%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48658%num)) (@Eref VarOrder.T (48657%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 77 (erefl true))).
   have [TL VL]:=field_50043 view true.
   have [TR VR]:=field_50042 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48656%num) (48658%num) (48657%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50041%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50043%num)) (@Eref VarOrder.T (50042%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 7 (erefl true))).
   have [TL VL]:=field_50043 view false.
   have [TR VR]:=field_50042 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50041%num) (50043%num) (50042%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50072 second store := (zext (5-2) [:: false; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50072 second store : bits := [::guard_50072 second store].
Lemma field_50072 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50072%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50072%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50072 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48687%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 78 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48687%num) (48693%num) 5 2 [:: false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48687%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50072%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 8 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50072%num) (50078%num) 5 2 [:: false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50072%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50040 second store : bits := OperandForwardMux.operand_mask64 (guard_50072 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50071 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50040 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50040%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50040%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50040 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48655%num) (@Emux VarOrder.T (@Eref VarOrder.T (48687%num)) (@Eref VarOrder.T (48686%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 79 (erefl true))).
   have [TG VG]:=field_50072 view true.
   unfold value_50072 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50071 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48655%num) (48687%num) (48686%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50040%num) (@Emux VarOrder.T (@Eref VarOrder.T (50072%num)) (@Eref VarOrder.T (50071%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 9 (erefl true))).
   have [TG VG]:=field_50072 view false.
   unfold value_50072 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50071 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50040%num) (50072%num) (50071%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50039 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50041 second store) (value_50040 second store)).
Lemma field_50039 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50039%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50039%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50039 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48654%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48656%num)) (@Eref VarOrder.T (48655%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 80 (erefl true))).
   have [TL VL]:=field_50041 view true.
   have [TR VR]:=field_50040 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48654%num) (48656%num) (48655%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50039%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50041%num)) (@Eref VarOrder.T (50040%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 10 (erefl true))).
   have [TL VL]:=field_50041 view false.
   have [TR VR]:=field_50040 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50039%num) (50041%num) (50040%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50070 second store := (zext (5-2) [:: true; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50070 second store : bits := [::guard_50070 second store].
Lemma field_50070 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50070%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50070%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50070 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48685%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 81 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48685%num) (48693%num) 5 2 [:: true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48685%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50070%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 11 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50070%num) (50078%num) 5 2 [:: true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50070%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50038 second store : bits := OperandForwardMux.operand_mask64 (guard_50070 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50069 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50038 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50038%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50038%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50038 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48653%num) (@Emux VarOrder.T (@Eref VarOrder.T (48685%num)) (@Eref VarOrder.T (48684%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 82 (erefl true))).
   have [TG VG]:=field_50070 view true.
   unfold value_50070 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50069 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48653%num) (48685%num) (48684%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50038%num) (@Emux VarOrder.T (@Eref VarOrder.T (50070%num)) (@Eref VarOrder.T (50069%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 12 (erefl true))).
   have [TG VG]:=field_50070 view false.
   unfold value_50070 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50069 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50038%num) (50070%num) (50069%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50037 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50039 second store) (value_50038 second store)).
Lemma field_50037 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50037%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50037%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50037 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48652%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48654%num)) (@Eref VarOrder.T (48653%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 83 (erefl true))).
   have [TL VL]:=field_50039 view true.
   have [TR VR]:=field_50038 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48652%num) (48654%num) (48653%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50037%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50039%num)) (@Eref VarOrder.T (50038%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 13 (erefl true))).
   have [TL VL]:=field_50039 view false.
   have [TR VR]:=field_50038 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50037%num) (50039%num) (50038%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50068 second store := (zext (5-3) [:: false; false; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50068 second store : bits := [::guard_50068 second store].
Lemma field_50068 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50068%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50068%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50068 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48683%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 84 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48683%num) (48693%num) 5 3 [:: false; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48683%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50068%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 14 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50068%num) (50078%num) 5 3 [:: false; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50068%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50036 second store : bits := OperandForwardMux.operand_mask64 (guard_50068 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50067 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50036 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50036%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50036%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50036 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48651%num) (@Emux VarOrder.T (@Eref VarOrder.T (48683%num)) (@Eref VarOrder.T (48682%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 85 (erefl true))).
   have [TG VG]:=field_50068 view true.
   unfold value_50068 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50067 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48651%num) (48683%num) (48682%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50036%num) (@Emux VarOrder.T (@Eref VarOrder.T (50068%num)) (@Eref VarOrder.T (50067%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 15 (erefl true))).
   have [TG VG]:=field_50068 view false.
   unfold value_50068 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50067 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50036%num) (50068%num) (50067%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50035 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50037 second store) (value_50036 second store)).
Lemma field_50035 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50035%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50035%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50035 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48650%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48652%num)) (@Eref VarOrder.T (48651%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 86 (erefl true))).
   have [TL VL]:=field_50037 view true.
   have [TR VR]:=field_50036 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48650%num) (48652%num) (48651%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50035%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50037%num)) (@Eref VarOrder.T (50036%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 16 (erefl true))).
   have [TL VL]:=field_50037 view false.
   have [TR VR]:=field_50036 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50035%num) (50037%num) (50036%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50066 second store := (zext (5-3) [:: true; false; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50066 second store : bits := [::guard_50066 second store].
Lemma field_50066 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50066%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50066%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50066 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48681%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 87 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48681%num) (48693%num) 5 3 [:: true; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48681%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50066%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 17 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50066%num) (50078%num) 5 3 [:: true; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50066%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50034 second store : bits := OperandForwardMux.operand_mask64 (guard_50066 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50065 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50034 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50034%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50034%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50034 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48649%num) (@Emux VarOrder.T (@Eref VarOrder.T (48681%num)) (@Eref VarOrder.T (48680%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 88 (erefl true))).
   have [TG VG]:=field_50066 view true.
   unfold value_50066 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50065 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48649%num) (48681%num) (48680%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50034%num) (@Emux VarOrder.T (@Eref VarOrder.T (50066%num)) (@Eref VarOrder.T (50065%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 18 (erefl true))).
   have [TG VG]:=field_50066 view false.
   unfold value_50066 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50065 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50034%num) (50066%num) (50065%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50033 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50035 second store) (value_50034 second store)).
Lemma field_50033 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50033%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50033%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50033 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48648%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48650%num)) (@Eref VarOrder.T (48649%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 89 (erefl true))).
   have [TL VL]:=field_50035 view true.
   have [TR VR]:=field_50034 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48648%num) (48650%num) (48649%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50033%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50035%num)) (@Eref VarOrder.T (50034%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 19 (erefl true))).
   have [TL VL]:=field_50035 view false.
   have [TR VR]:=field_50034 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50033%num) (50035%num) (50034%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50064 second store := (zext (5-3) [:: false; true; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50064 second store : bits := [::guard_50064 second store].
Lemma field_50064 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50064%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50064%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50064 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48679%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 90 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48679%num) (48693%num) 5 3 [:: false; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48679%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50064%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 20 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50064%num) (50078%num) 5 3 [:: false; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50064%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50032 second store : bits := OperandForwardMux.operand_mask64 (guard_50064 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50063 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50032 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50032%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50032%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50032 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48647%num) (@Emux VarOrder.T (@Eref VarOrder.T (48679%num)) (@Eref VarOrder.T (48678%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 91 (erefl true))).
   have [TG VG]:=field_50064 view true.
   unfold value_50064 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50063 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48647%num) (48679%num) (48678%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50032%num) (@Emux VarOrder.T (@Eref VarOrder.T (50064%num)) (@Eref VarOrder.T (50063%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 21 (erefl true))).
   have [TG VG]:=field_50064 view false.
   unfold value_50064 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50063 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50032%num) (50064%num) (50063%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50031 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50033 second store) (value_50032 second store)).
Lemma field_50031 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50031%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50031%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50031 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48646%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48648%num)) (@Eref VarOrder.T (48647%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 92 (erefl true))).
   have [TL VL]:=field_50033 view true.
   have [TR VR]:=field_50032 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48646%num) (48648%num) (48647%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50031%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50033%num)) (@Eref VarOrder.T (50032%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 22 (erefl true))).
   have [TL VL]:=field_50033 view false.
   have [TR VR]:=field_50032 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50031%num) (50033%num) (50032%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50062 second store := (zext (5-3) [:: true; true; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50062 second store : bits := [::guard_50062 second store].
Lemma field_50062 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50062%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50062%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50062 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48677%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 93 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48677%num) (48693%num) 5 3 [:: true; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48677%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50062%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 23 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50062%num) (50078%num) 5 3 [:: true; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50062%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50030 second store : bits := OperandForwardMux.operand_mask64 (guard_50062 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50061 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50030 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50030%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50030%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50030 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48645%num) (@Emux VarOrder.T (@Eref VarOrder.T (48677%num)) (@Eref VarOrder.T (48676%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 94 (erefl true))).
   have [TG VG]:=field_50062 view true.
   unfold value_50062 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50061 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48645%num) (48677%num) (48676%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50030%num) (@Emux VarOrder.T (@Eref VarOrder.T (50062%num)) (@Eref VarOrder.T (50061%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 24 (erefl true))).
   have [TG VG]:=field_50062 view false.
   unfold value_50062 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50061 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50030%num) (50062%num) (50061%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50029 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50031 second store) (value_50030 second store)).
Lemma field_50029 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50029%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50029%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50029 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48644%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48646%num)) (@Eref VarOrder.T (48645%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 95 (erefl true))).
   have [TL VL]:=field_50031 view true.
   have [TR VR]:=field_50030 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48644%num) (48646%num) (48645%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50029%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50031%num)) (@Eref VarOrder.T (50030%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 25 (erefl true))).
   have [TL VL]:=field_50031 view false.
   have [TR VR]:=field_50030 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50029%num) (50031%num) (50030%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50060 second store := (zext (5-4) [:: false; false; false; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50060 second store : bits := [::guard_50060 second store].
Lemma field_50060 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50060%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50060%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50060 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48675%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 96 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48675%num) (48693%num) 5 4 [:: false; false; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48675%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50060%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 26 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50060%num) (50078%num) 5 4 [:: false; false; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50060%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50028 second store : bits := OperandForwardMux.operand_mask64 (guard_50060 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50059 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50028 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50028%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50028%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50028 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48643%num) (@Emux VarOrder.T (@Eref VarOrder.T (48675%num)) (@Eref VarOrder.T (48674%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 97 (erefl true))).
   have [TG VG]:=field_50060 view true.
   unfold value_50060 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50059 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48643%num) (48675%num) (48674%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50028%num) (@Emux VarOrder.T (@Eref VarOrder.T (50060%num)) (@Eref VarOrder.T (50059%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 27 (erefl true))).
   have [TG VG]:=field_50060 view false.
   unfold value_50060 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50059 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50028%num) (50060%num) (50059%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50027 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50029 second store) (value_50028 second store)).
Lemma field_50027 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50027%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50027%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50027 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48642%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48644%num)) (@Eref VarOrder.T (48643%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 98 (erefl true))).
   have [TL VL]:=field_50029 view true.
   have [TR VR]:=field_50028 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48642%num) (48644%num) (48643%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50027%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50029%num)) (@Eref VarOrder.T (50028%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 28 (erefl true))).
   have [TL VL]:=field_50029 view false.
   have [TR VR]:=field_50028 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50027%num) (50029%num) (50028%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50058 second store := (zext (5-4) [:: true; false; false; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50058 second store : bits := [::guard_50058 second store].
Lemma field_50058 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50058%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50058%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50058 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48673%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; false; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 99 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48673%num) (48693%num) 5 4 [:: true; false; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48673%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50058%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; false; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 29 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50058%num) (50078%num) 5 4 [:: true; false; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50058%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50026 second store : bits := OperandForwardMux.operand_mask64 (guard_50058 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50057 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50026 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50026%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50026%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50026 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48641%num) (@Emux VarOrder.T (@Eref VarOrder.T (48673%num)) (@Eref VarOrder.T (48672%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 100 (erefl true))).
   have [TG VG]:=field_50058 view true.
   unfold value_50058 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50057 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48641%num) (48673%num) (48672%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50026%num) (@Emux VarOrder.T (@Eref VarOrder.T (50058%num)) (@Eref VarOrder.T (50057%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 30 (erefl true))).
   have [TG VG]:=field_50058 view false.
   unfold value_50058 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50057 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50026%num) (50058%num) (50057%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50025 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50027 second store) (value_50026 second store)).
Lemma field_50025 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50025%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50025%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50025 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48640%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48642%num)) (@Eref VarOrder.T (48641%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 101 (erefl true))).
   have [TL VL]:=field_50027 view true.
   have [TR VR]:=field_50026 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48640%num) (48642%num) (48641%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50025%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50027%num)) (@Eref VarOrder.T (50026%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 31 (erefl true))).
   have [TL VL]:=field_50027 view false.
   have [TR VR]:=field_50026 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50025%num) (50027%num) (50026%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50056 second store := (zext (5-4) [:: false; true; false; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50056 second store : bits := [::guard_50056 second store].
Lemma field_50056 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50056%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50056%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50056 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48671%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; true; false; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 102 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48671%num) (48693%num) 5 4 [:: false; true; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48671%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50056%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; true; false; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 32 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50056%num) (50078%num) 5 4 [:: false; true; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50056%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50024 second store : bits := OperandForwardMux.operand_mask64 (guard_50056 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50055 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50024 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50024%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50024%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50024 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48639%num) (@Emux VarOrder.T (@Eref VarOrder.T (48671%num)) (@Eref VarOrder.T (48670%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 103 (erefl true))).
   have [TG VG]:=field_50056 view true.
   unfold value_50056 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50055 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48639%num) (48671%num) (48670%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50024%num) (@Emux VarOrder.T (@Eref VarOrder.T (50056%num)) (@Eref VarOrder.T (50055%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 33 (erefl true))).
   have [TG VG]:=field_50056 view false.
   unfold value_50056 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50055 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50024%num) (50056%num) (50055%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50023 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50025 second store) (value_50024 second store)).
Lemma field_50023 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50023%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50023%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50023 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48638%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48640%num)) (@Eref VarOrder.T (48639%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 104 (erefl true))).
   have [TL VL]:=field_50025 view true.
   have [TR VR]:=field_50024 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48638%num) (48640%num) (48639%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50023%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50025%num)) (@Eref VarOrder.T (50024%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 34 (erefl true))).
   have [TL VL]:=field_50025 view false.
   have [TR VR]:=field_50024 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50023%num) (50025%num) (50024%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50054 second store := (zext (5-4) [:: true; true; false; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50054 second store : bits := [::guard_50054 second store].
Lemma field_50054 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50054%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50054%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50054 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48669%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; false; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 105 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48669%num) (48693%num) 5 4 [:: true; true; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48669%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50054%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; false; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 35 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50054%num) (50078%num) 5 4 [:: true; true; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50054%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50022 second store : bits := OperandForwardMux.operand_mask64 (guard_50054 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50053 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50022 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50022%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50022%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50022 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48637%num) (@Emux VarOrder.T (@Eref VarOrder.T (48669%num)) (@Eref VarOrder.T (48668%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 106 (erefl true))).
   have [TG VG]:=field_50054 view true.
   unfold value_50054 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50053 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48637%num) (48669%num) (48668%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50022%num) (@Emux VarOrder.T (@Eref VarOrder.T (50054%num)) (@Eref VarOrder.T (50053%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 36 (erefl true))).
   have [TG VG]:=field_50054 view false.
   unfold value_50054 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50053 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50022%num) (50054%num) (50053%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50021 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50023 second store) (value_50022 second store)).
Lemma field_50021 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50021%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50021%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50021 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48636%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48638%num)) (@Eref VarOrder.T (48637%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 107 (erefl true))).
   have [TL VL]:=field_50023 view true.
   have [TR VR]:=field_50022 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48636%num) (48638%num) (48637%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50021%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50023%num)) (@Eref VarOrder.T (50022%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 37 (erefl true))).
   have [TL VL]:=field_50023 view false.
   have [TR VR]:=field_50022 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50021%num) (50023%num) (50022%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50052 second store := (zext (5-4) [:: false; false; true; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50052 second store : bits := [::guard_50052 second store].
Lemma field_50052 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50052%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50052%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50052 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48667%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; true; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 108 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48667%num) (48693%num) 5 4 [:: false; false; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48667%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50052%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; true; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 38 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50052%num) (50078%num) 5 4 [:: false; false; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50052%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50020 second store : bits := OperandForwardMux.operand_mask64 (guard_50052 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50051 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50020 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50020%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50020%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50020 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48635%num) (@Emux VarOrder.T (@Eref VarOrder.T (48667%num)) (@Eref VarOrder.T (48666%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 109 (erefl true))).
   have [TG VG]:=field_50052 view true.
   unfold value_50052 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50051 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48635%num) (48667%num) (48666%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50020%num) (@Emux VarOrder.T (@Eref VarOrder.T (50052%num)) (@Eref VarOrder.T (50051%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 39 (erefl true))).
   have [TG VG]:=field_50052 view false.
   unfold value_50052 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50051 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50020%num) (50052%num) (50051%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50019 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50021 second store) (value_50020 second store)).
Lemma field_50019 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50019%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50019%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50019 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48634%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48636%num)) (@Eref VarOrder.T (48635%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 110 (erefl true))).
   have [TL VL]:=field_50021 view true.
   have [TR VR]:=field_50020 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48634%num) (48636%num) (48635%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50019%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50021%num)) (@Eref VarOrder.T (50020%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 40 (erefl true))).
   have [TL VL]:=field_50021 view false.
   have [TR VR]:=field_50020 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50019%num) (50021%num) (50020%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50050 second store := (zext (5-4) [:: true; false; true; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50050 second store : bits := [::guard_50050 second store].
Lemma field_50050 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50050%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50050%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50050 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48665%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; true; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 111 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48665%num) (48693%num) 5 4 [:: true; false; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48665%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50050%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; true; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 41 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50050%num) (50078%num) 5 4 [:: true; false; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50050%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50018 second store : bits := OperandForwardMux.operand_mask64 (guard_50050 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50049 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50018 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50018%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50018%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50018 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48633%num) (@Emux VarOrder.T (@Eref VarOrder.T (48665%num)) (@Eref VarOrder.T (48664%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 112 (erefl true))).
   have [TG VG]:=field_50050 view true.
   unfold value_50050 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50049 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48633%num) (48665%num) (48664%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50018%num) (@Emux VarOrder.T (@Eref VarOrder.T (50050%num)) (@Eref VarOrder.T (50049%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 42 (erefl true))).
   have [TG VG]:=field_50050 view false.
   unfold value_50050 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50049 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50018%num) (50050%num) (50049%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50017 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50019 second store) (value_50018 second store)).
Lemma field_50017 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50017%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50017%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50017 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48632%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48634%num)) (@Eref VarOrder.T (48633%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 113 (erefl true))).
   have [TL VL]:=field_50019 view true.
   have [TR VR]:=field_50018 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48632%num) (48634%num) (48633%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50017%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50019%num)) (@Eref VarOrder.T (50018%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 43 (erefl true))).
   have [TL VL]:=field_50019 view false.
   have [TR VR]:=field_50018 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50017%num) (50019%num) (50018%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50048 second store := (zext (5-4) [:: false; true; true; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50048 second store : bits := [::guard_50048 second store].
Lemma field_50048 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50048%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50048%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50048 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48663%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; true; true; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 114 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48663%num) (48693%num) 5 4 [:: false; true; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48663%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50048%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; true; true; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 44 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50048%num) (50078%num) 5 4 [:: false; true; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50048%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50016 second store : bits := OperandForwardMux.operand_mask64 (guard_50048 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50047 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50016 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50016%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50016%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50016 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48631%num) (@Emux VarOrder.T (@Eref VarOrder.T (48663%num)) (@Eref VarOrder.T (48662%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 115 (erefl true))).
   have [TG VG]:=field_50048 view true.
   unfold value_50048 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50047 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48631%num) (48663%num) (48662%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50016%num) (@Emux VarOrder.T (@Eref VarOrder.T (50048%num)) (@Eref VarOrder.T (50047%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 45 (erefl true))).
   have [TG VG]:=field_50048 view false.
   unfold value_50048 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50047 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50016%num) (50048%num) (50047%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50015 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50017 second store) (value_50016 second store)).
Lemma field_50015 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50015%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50015%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50015 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48630%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48632%num)) (@Eref VarOrder.T (48631%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 116 (erefl true))).
   have [TL VL]:=field_50017 view true.
   have [TR VR]:=field_50016 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48630%num) (48632%num) (48631%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50015%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50017%num)) (@Eref VarOrder.T (50016%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 46 (erefl true))).
   have [TL VL]:=field_50017 view false.
   have [TR VR]:=field_50016 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50015%num) (50017%num) (50016%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50046 second store := (zext (5-4) [:: true; true; true; true] == (from_nat 5 (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store)))).
Definition value_50046 second store : bits := [::guard_50046 second store].
Lemma field_50046 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50046%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50046%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50046 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48661%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; true; true]) (@Eref VarOrder.T (48693%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 117 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view true.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view true.
   have KW:size (Store.acc (48693%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48661%num) (48693%num) 5 4 [:: true; true; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48661%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50046%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; true; true]) (@Eref VarOrder.T (50078%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 47 (erefl true))).
   have KT:=DUTRVCImmediatePriorityTypes.DUTRVCImmediatePriorityTypes.actual_tag_type view false.
   have KV:=DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false.
   have KW:size (Store.acc (50078%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50046%num) (50078%num) 5 4 [:: true; true; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50046%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50014 second store : bits := (if guard_50046 second store then LoCircuit.LoCircuit.fit (Fuint 64) [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false] else zeros 64).
Lemma field_50014 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50014%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50014%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50014 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48629%num) (@Emux VarOrder.T (@Eref VarOrder.T (48661%num)) (@Econst VarOrder.T (Fuint 64) [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 118 (erefl true))).
   have [TG VG]:=field_50046 view true.
   unfold value_50046 in VG.
   have [Typed Value]:=ImmediateLookupNodeSemantics.ImmediateLookupNodeSemantics.literal_mask64 choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48629%num) (48661%num) [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false] _ Logic.eq_refl VG Equation.
   exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50014%num) (@Emux VarOrder.T (@Eref VarOrder.T (50046%num)) (@Econst VarOrder.T (Fuint 64) [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 48 (erefl true))).
   have [TG VG]:=field_50046 view false.
   unfold value_50046 in VG.
   have [Typed Value]:=ImmediateLookupNodeSemantics.ImmediateLookupNodeSemantics.literal_mask64 choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50014%num) (50046%num) [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false] _ Logic.eq_refl VG Equation.
   exact (conj Typed Value).
Qed.
Definition value_50013 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50015 second store) (value_50014 second store)).
Lemma field_50013 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50013%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50013%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50013 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48628%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48630%num)) (@Eref VarOrder.T (48629%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 119 (erefl true))).
   have [TL VL]:=field_50015 view true.
   have [TR VR]:=field_50014 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48628%num) (48630%num) (48629%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50013%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50015%num)) (@Eref VarOrder.T (50014%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 49 (erefl true))).
   have [TL VL]:=field_50015 view false.
   have [TR VR]:=field_50014 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50013%num) (50015%num) (50014%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition value_50010 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (value_50013 second store).
Lemma field_50010 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50010%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50010%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50010 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48625%num) (@Eref VarOrder.T (48628%num))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 120 (erefl true))).
   have [TL VL]:=field_50013 view true.
   have [Typed Value]:=ImmediateLookupNodeSemantics.ImmediateLookupNodeSemantics.reference64 choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48625%num) (48628%num) TL Equation.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50010%num) (@Eref VarOrder.T (50013%num))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 50 (erefl true))).
   have [TL VL]:=field_50013 view false.
   have [Typed Value]:=ImmediateLookupNodeSemantics.ImmediateLookupNodeSemantics.reference64 choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50010%num) (50013%num) TL Equation.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition guard_50212 second store := (zext (4-3) [:: false; false; true] == (from_nat 4 (DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class second store))).
Definition value_50212 second store : bits := [::guard_50212 second store].
Lemma field_50212 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50212%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50212%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50212 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48827%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (48580%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 121 (erefl true))).
   have KT:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (48580%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; right; left; reflexivity).
   have KV:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view true.
   have KW:size (Store.acc (48580%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48827%num) (48580%num) 4 3 [:: false; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48827%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50212%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (49965%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 51 (erefl true))).
   have KT:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (49965%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; left; reflexivity).
   have KV:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
   have KW:size (Store.acc (49965%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50212%num) (49965%num) 4 3 [:: false; false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50212%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50200 second store : bits := OperandForwardMux.operand_mask64 (guard_50212 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50211 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50200 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50200%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50200%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50200 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48815%num) (@Emux VarOrder.T (@Eref VarOrder.T (48827%num)) (@Eref VarOrder.T (48826%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 122 (erefl true))).
   have [TG VG]:=field_50212 view true.
   unfold value_50212 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50211 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48815%num) (48827%num) (48826%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50200%num) (@Emux VarOrder.T (@Eref VarOrder.T (50212%num)) (@Eref VarOrder.T (50211%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 52 (erefl true))).
   have [TG VG]:=field_50212 view false.
   unfold value_50212 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50211 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50200%num) (50212%num) (50211%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition guard_50210 second store := (zext (4-2) [:: false; true] == (from_nat 4 (DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class second store))).
Definition value_50210 second store : bits := [::guard_50210 second store].
Lemma field_50210 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50210%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50210%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50210 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48825%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (48580%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 123 (erefl true))).
   have KT:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (48580%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; right; left; reflexivity).
   have KV:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view true.
   have KW:size (Store.acc (48580%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48825%num) (48580%num) 4 2 [:: false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48825%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50210%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49965%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 53 (erefl true))).
   have KT:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (49965%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; left; reflexivity).
   have KV:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
   have KW:size (Store.acc (49965%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50210%num) (49965%num) 4 2 [:: false; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50210%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50199 second store : bits := OperandForwardMux.operand_mask64 (guard_50210 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50209 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50199 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50199%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50199%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50199 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48814%num) (@Emux VarOrder.T (@Eref VarOrder.T (48825%num)) (@Eref VarOrder.T (48824%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 124 (erefl true))).
   have [TG VG]:=field_50210 view true.
   unfold value_50210 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50209 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48814%num) (48825%num) (48824%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50199%num) (@Emux VarOrder.T (@Eref VarOrder.T (50210%num)) (@Eref VarOrder.T (50209%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 54 (erefl true))).
   have [TG VG]:=field_50210 view false.
   unfold value_50210 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50209 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50199%num) (50210%num) (50209%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50198 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50200 second store) (value_50199 second store)).
Lemma field_50198 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50198%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50198%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50198 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48813%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48815%num)) (@Eref VarOrder.T (48814%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 125 (erefl true))).
   have [TL VL]:=field_50200 view true.
   have [TR VR]:=field_50199 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48813%num) (48815%num) (48814%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50198%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50200%num)) (@Eref VarOrder.T (50199%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 55 (erefl true))).
   have [TL VL]:=field_50200 view false.
   have [TR VR]:=field_50199 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50198%num) (50200%num) (50199%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50208 second store := (zext (4-4) [:: true; true; true; true] == (from_nat 4 (DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class second store))).
Definition value_50208 second store : bits := [::guard_50208 second store].
Lemma field_50208 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50208%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50208%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50208 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48823%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; true; true]) (@Eref VarOrder.T (48580%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 126 (erefl true))).
   have KT:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (48580%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; right; left; reflexivity).
   have KV:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view true.
   have KW:size (Store.acc (48580%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48823%num) (48580%num) 4 4 [:: true; true; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48823%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50208%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; true; true]) (@Eref VarOrder.T (49965%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 56 (erefl true))).
   have KT:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (49965%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; left; reflexivity).
   have KV:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
   have KW:size (Store.acc (49965%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50208%num) (49965%num) 4 4 [:: true; true; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50208%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50197 second store : bits := OperandForwardMux.operand_mask64 (guard_50208 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50207 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50197 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50197%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50197%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50197 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48812%num) (@Emux VarOrder.T (@Eref VarOrder.T (48823%num)) (@Eref VarOrder.T (48822%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 127 (erefl true))).
   have [TG VG]:=field_50208 view true.
   unfold value_50208 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50207 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48812%num) (48823%num) (48822%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50197%num) (@Emux VarOrder.T (@Eref VarOrder.T (50208%num)) (@Eref VarOrder.T (50207%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 57 (erefl true))).
   have [TG VG]:=field_50208 view false.
   unfold value_50208 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50207 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50197%num) (50208%num) (50207%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50196 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50198 second store) (value_50197 second store)).
Lemma field_50196 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50196%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50196%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50196 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48811%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48813%num)) (@Eref VarOrder.T (48812%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 128 (erefl true))).
   have [TL VL]:=field_50198 view true.
   have [TR VR]:=field_50197 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48811%num) (48813%num) (48812%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50196%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50198%num)) (@Eref VarOrder.T (50197%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 58 (erefl true))).
   have [TL VL]:=field_50198 view false.
   have [TR VR]:=field_50197 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50196%num) (50198%num) (50197%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50206 second store := (zext (4-1) [:: true] == (from_nat 4 (DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class second store))).
Definition value_50206 second store : bits := [::guard_50206 second store].
Lemma field_50206 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50206%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50206%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50206 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48821%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (48580%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 129 (erefl true))).
   have KT:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (48580%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; right; left; reflexivity).
   have KV:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view true.
   have KW:size (Store.acc (48580%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48821%num) (48580%num) 4 1 [:: true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48821%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50206%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49965%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 59 (erefl true))).
   have KT:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (49965%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; left; reflexivity).
   have KV:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
   have KW:size (Store.acc (49965%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50206%num) (49965%num) 4 1 [:: true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50206%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50195 second store : bits := OperandForwardMux.operand_mask64 (guard_50206 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50205 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50195 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50195%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50195%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50195 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48810%num) (@Emux VarOrder.T (@Eref VarOrder.T (48821%num)) (@Eref VarOrder.T (48820%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 130 (erefl true))).
   have [TG VG]:=field_50206 view true.
   unfold value_50206 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50205 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48810%num) (48821%num) (48820%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50195%num) (@Emux VarOrder.T (@Eref VarOrder.T (50206%num)) (@Eref VarOrder.T (50205%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 60 (erefl true))).
   have [TG VG]:=field_50206 view false.
   unfold value_50206 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50205 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50195%num) (50206%num) (50205%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50194 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50196 second store) (value_50195 second store)).
Lemma field_50194 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50194%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50194%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50194 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48809%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48811%num)) (@Eref VarOrder.T (48810%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 131 (erefl true))).
   have [TL VL]:=field_50196 view true.
   have [TR VR]:=field_50195 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48809%num) (48811%num) (48810%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50194%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50196%num)) (@Eref VarOrder.T (50195%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 61 (erefl true))).
   have [TL VL]:=field_50196 view false.
   have [TR VR]:=field_50195 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50194%num) (50196%num) (50195%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50204 second store := (zext (4-3) [:: false; true; true] == (from_nat 4 (DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class second store))).
Definition value_50204 second store : bits := [::guard_50204 second store].
Lemma field_50204 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50204%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50204%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50204 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48819%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (48580%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 132 (erefl true))).
   have KT:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (48580%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; right; left; reflexivity).
   have KV:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view true.
   have KW:size (Store.acc (48580%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48819%num) (48580%num) 4 3 [:: false; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48819%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50204%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (49965%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 62 (erefl true))).
   have KT:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (49965%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; left; reflexivity).
   have KV:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
   have KW:size (Store.acc (49965%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50204%num) (49965%num) 4 3 [:: false; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50204%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50193 second store : bits := OperandForwardMux.operand_mask64 (guard_50204 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50203 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50193 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50193%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50193%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50193 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48808%num) (@Emux VarOrder.T (@Eref VarOrder.T (48819%num)) (@Eref VarOrder.T (48818%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 133 (erefl true))).
   have [TG VG]:=field_50204 view true.
   unfold value_50204 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50203 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48808%num) (48819%num) (48818%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50193%num) (@Emux VarOrder.T (@Eref VarOrder.T (50204%num)) (@Eref VarOrder.T (50203%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 63 (erefl true))).
   have [TG VG]:=field_50204 view false.
   unfold value_50204 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50203 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50193%num) (50204%num) (50203%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50192 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50194 second store) (value_50193 second store)).
Lemma field_50192 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50192%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50192%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50192 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48807%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48809%num)) (@Eref VarOrder.T (48808%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 134 (erefl true))).
   have [TL VL]:=field_50194 view true.
   have [TR VR]:=field_50193 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48807%num) (48809%num) (48808%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50192%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50194%num)) (@Eref VarOrder.T (50193%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 64 (erefl true))).
   have [TL VL]:=field_50194 view false.
   have [TR VR]:=field_50193 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50192%num) (50194%num) (50193%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition guard_50202 second store := (zext (4-3) [:: true; true; true] == (from_nat 4 (DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class second store))).
Definition value_50202 second store : bits := [::guard_50202 second store].
Lemma field_50202 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50202%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (identifier second (50202%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50202 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48817%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (48580%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 135 (erefl true))).
   have KT:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (48580%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; right; left; reflexivity).
   have KV:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view true.
   have KW:size (Store.acc (48580%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48817%num) (48580%num) 4 3 [:: true; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48817%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50202%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (49965%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 65 (erefl true))).
   have KT:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (49965%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; left; reflexivity).
   have KV:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
   have KW:size (Store.acc (49965%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite KV size_from_nat.
   have Value:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50202%num) (49965%num) 4 3 [:: true; true; true] (erefl true) Logic.eq_refl KW KT Equation.
   split.
   + exact (proj1 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50202%num) _ Equation Logic.eq_refl)).
   + rewrite KV in Value. exact Value.
Qed.
Definition value_50191 second store : bits := OperandForwardMux.operand_mask64 (guard_50202 second store) (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50201 (DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
Lemma field_50191 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50191%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50191%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50191 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48806%num) (@Emux VarOrder.T (@Eref VarOrder.T (48817%num)) (@Eref VarOrder.T (48816%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 136 (erefl true))).
   have [TG VG]:=field_50202 view true.
   unfold value_50202 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50201 view true.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48806%num) (48817%num) (48816%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50191%num) (@Emux VarOrder.T (@Eref VarOrder.T (50202%num)) (@Eref VarOrder.T (50201%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 66 (erefl true))).
   have [TG VG]:=field_50202 view false.
   unfold value_50202 in VG.
   have [TL VL]:=DUTImmediatePayloadFields.DUTImmediatePayloadFields.field_50201 view false.
   have [Typed Value]:=OperandMaskedNode.operand_masked_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50191%num) (50202%num) (50201%num) _ Equation TL VG.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_50012 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (orB (value_50192 second store) (value_50191 second store)).
Lemma field_50012 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50012%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50012%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50012 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48627%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (48807%num)) (@Eref VarOrder.T (48806%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 137 (erefl true))).
   have [TL VL]:=field_50192 view true.
   have [TR VR]:=field_50191 view true.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48627%num) (48807%num) (48806%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50012%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50192%num)) (@Eref VarOrder.T (50191%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 67 (erefl true))).
   have [TL VL]:=field_50192 view false.
   have [TR VR]:=field_50191 view false.
   have [Typed Value]:=OperandOrNode.operand_or_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50012%num) (50192%num) (50191%num) Equation TL TR.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Definition value_50009 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (value_50012 second store).
Lemma field_50009 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (50009%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (50009%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_50009 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48624%num) (@Eref VarOrder.T (48627%num))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 138 (erefl true))).
   have [TL VL]:=field_50012 view true.
   have [Typed Value]:=ImmediateLookupNodeSemantics.ImmediateLookupNodeSemantics.reference64 choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48624%num) (48627%num) TL Equation.
   rewrite VL in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (50009%num) (@Eref VarOrder.T (50012%num))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 68 (erefl true))).
   have [TL VL]:=field_50012 view false.
   have [Typed Value]:=ImmediateLookupNodeSemantics.ImmediateLookupNodeSemantics.reference64 choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50009%num) (50012%num) TL Equation.
   rewrite VL in Value. exact (conj Typed Value).
Qed.
Definition value_49900 second store : bits := LoCircuit.LoCircuit.fit (Fuint 64) (if DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store then value_50010 second store else value_50009 second store).
Lemma field_49900 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (identifier second (49900%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (identifier second (49900%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=value_49900 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second.
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (48514%num) (@Emux VarOrder.T (@Eref VarOrder.T (48626%num)) (@Eref VarOrder.T (48625%num)) (@Eref VarOrder.T (48624%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 139 (erefl true))).
   have [TL VL]:=field_50010 view true.
   have [TR VR]:=field_50009 view true.
   have VG:=DUTRawRegisterSource.DUTRawRegisterSource.actual_compressed_flag_1 view.
   have [Typed Value]:=ImmediateLookupNodeSemantics.ImmediateLookupNodeSemantics.mux64 choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48514%num) (48626%num) (48625%num) (48624%num) _ TL TR VG Equation.
   rewrite VL VR in Value. exact (conj Typed Value).
 - have Equation:=DUTImmediateLookupNodes.DUTImmediateLookupNodes.node_equation view (49900%num) (@Emux VarOrder.T (@Eref VarOrder.T (50011%num)) (@Eref VarOrder.T (50010%num)) (@Eref VarOrder.T (50009%num)))
   ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTImmediateLookupNodes.DUTImmediateLookupNodes.all_nodes 69 (erefl true))).
   have [TL VL]:=field_50010 view false.
   have [TR VR]:=field_50009 view false.
   have VG:=DUTRawRegisterSource.DUTRawRegisterSource.actual_compressed_flag_0 view.
   have [Typed Value]:=ImmediateLookupNodeSemantics.ImmediateLookupNodeSemantics.mux64 choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (49900%num) (50011%num) (50010%num) (50009%num) _ TL TR VG Equation.
   rewrite VL VR in Value. exact (conj Typed Value).
Qed.
Print Assumptions field_50013.
Print Assumptions field_50012.
Print Assumptions field_49900.
End DUTImmediateLookup.
