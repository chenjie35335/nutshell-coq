From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import TypeFlowCertificates NutCoreModel DUTSLLWLocalFacts DUTSLL64Bindings LoExpressionFacts ParameterizedRFTransitionCone.
From NutProof Require DUTSLLWLeaf SLLWArithmeticFacts Word32SignExtensionDirectCone Word32SignExtensionFacts ReferenceImmediateMuxSemantics.
Module DUTSLLWOutput.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member := apply DUTSLL64Bindings.DUTSLL64Bindings.pending;cbn [DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto.
Ltac type64 := apply DUTSLLWLocalFacts.DUTSLLWLocalFacts.type64;cbn [DUTSLL64Bindings.DUTSLL64Bindings.targets64 List.In];tauto.
Lemma adder_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 45791%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 have[Frontier Equations]:=DUTSLLWLocalFacts.DUTSLLWLocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.DUTSLL64Bindings.type_frontier DUTSLL64Bindings.DUTSLL64Bindings.type_nodes [::45791%num](Fuint 65)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl 45791%num(or_introl Logic.eq_refl)).
Qed.
Ltac type65:=first[apply adder_type|apply DUTSLLWLocalFacts.DUTSLLWLocalFacts.type65;cbn[DUTSLL64Bindings.DUTSLL64Bindings.targets65 List.In];tauto].
Lemma mux_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink control left right bit :
 List.In (@Snode VarOrder.T sink (@Emux VarOrder.T (@Eref VarOrder.T control) (@Eref VarOrder.T left) (@Eref VarOrder.T right))) DUTSLL64Bindings.DUTSLL64Bindings.statements ->
 TE.vtyp left (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 -> TE.vtyp right (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65 ->
 Store.acc control (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit] ->
 Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (if bit then zext 1 (Store.acc left (ActualRegisterLane.ActualRegisterLane.lane_store view)) else Store.acc right (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Left Right Control.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (DUTSLL64Bindings.DUTSLL64Bindings.pending _ Member)) erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite Left Right Control in Value.
 destruct bit;cbn -[LoCircuit.LoCircuit.fit zext] in Value;rewrite ?zext0 in Value;exact Value.
Qed.
Lemma output_low {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41695%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64 (Store.acc (45568%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (41695%num)
 (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (45568%num))) ltac:(member).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (45568%num))) choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (41695%num))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view) erefl) in Value.
 have Equal:=Some_inj Value. subst word.
 change (Store.acc (41695%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp (41695%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))
 (extract 63 0(Store.acc (45568%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Sink.
 have Typ:TE.vtyp (41695%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by type64.
 rewrite Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Sink.
 have Extract:extract 63 0(Store.acc (45568%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=low 64(Store.acc (45568%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { symmetry. exact (@low_as_extract 64 _ erefl). }
 rewrite Extract low_low in Sink;[exact Sink|reflexivity].
Qed.
Lemma low_padded word : low 64(LoCircuit.LoCircuit.fit(Fuint 65)(zext 1(LoCircuit.LoCircuit.fit(Fuint 64) word)))=LoCircuit.LoCircuit.fit(Fuint 64) word.
Proof.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low; last reflexivity.
 have Size:size(low 64 word) = 64 by rewrite size_low.
 have Padding:=@low_zext 1 (low 64 word). rewrite Size in Padding. exact Padding.
Qed.
Theorem selected_output {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 33 ->
 Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(SLLWArithmeticFacts.SLLWArithmeticFacts.unword(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Selected.
 have Leaf:=DUTSLLWLeaf.DUTSLLWLeaf.actual_leaf view Selected.
 have Control45840:=DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.DUTSLLWLocalFacts.SllwOp 45840%num true Selected ltac:(cbn[DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45836:=mux_value view 45836%num 45840%num 45839%num 45791%num true ltac:(cbn[DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45840.
 have Control45838:=DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.DUTSLLWLocalFacts.SllwOp 45838%num false Selected ltac:(cbn[DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45833:=mux_value view 45833%num 45838%num 45837%num 45836%num false ltac:(cbn[DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45838.
 have Control45835:=DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.DUTSLLWLocalFacts.SllwOp 45835%num false Selected ltac:(cbn[DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45831:=mux_value view 45831%num 45835%num 45834%num 45833%num false ltac:(cbn[DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45835.
 have Control45832:=DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.DUTSLLWLocalFacts.SllwOp (45832%num) false Selected ltac:(cbn [DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45828:=mux_value view (45828%num) (45832%num) (45810%num) (45831%num) false
 ltac:(cbn [DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45832.
 have Control45830:=DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.DUTSLLWLocalFacts.SllwOp (45830%num) (false) Selected ltac:(cbn [DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45825:=mux_value view (45825%num) (45830%num) (45829%num) (45828%num) (false)
 ltac:(cbn [DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45830.
 have Control45827:=DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.DUTSLLWLocalFacts.SllwOp (45827%num) false Selected ltac:(cbn [DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45822:=mux_value view (45822%num) (45827%num) (45826%num) (45825%num) false
 ltac:(cbn [DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45827.
 have Control45824:=DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.DUTSLLWLocalFacts.SllwOp (45824%num) false Selected ltac:(cbn [DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45818:=mux_value view (45818%num) (45824%num) (45823%num) (45822%num) false
 ltac:(cbn [DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45824.
 have Control45820:=DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.DUTSLLWLocalFacts.SllwOp (45820%num) (false) Selected ltac:(cbn [DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45811:=mux_value view (45811%num) (45820%num) (45819%num) (45818%num) (false)
 ltac:(cbn [DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45820.
 have Control45813:=DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.DUTSLLWLocalFacts.SllwOp (45813%num) (true) Selected ltac:(cbn [DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45741:=mux_value view (45741%num) (45813%num) (45812%num) (45811%num) (true)
 ltac:(cbn [DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45813.
 have Control45637:=DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.DUTSLLWLocalFacts.SllwOp (45637%num) (false) Selected ltac:(cbn [DUTSLLWLocalFacts.DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45568:=mux_value view (45568%num) (45637%num) (45742%num) (45741%num) (false)
 ltac:(cbn [DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45637.
 have EqLow:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,32)45814%num _ Logic.eq_refl Logic.eq_refl.
 have[LowType LowValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EqLow Logic.eq_refl.
 have InputType:TE.vtyp 45811%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65 by type65.
 cbn[LoFirrtl.type_of_fexpr]in LowType.
 change(Store.acc 45814%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 45811%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in LowValue.
 have LowWidth:size(Store.acc 45814%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite LowValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_ Word]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45814%num 45817%num 45816%num 45815%num 45812%num LowType LowWidth
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,33)45817%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,34)45816%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,35)45815%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,36)45812%num _ Logic.eq_refl Logic.eq_refl).
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite LowValue E45811 E45818 E45822 E45825 E45828 E45831 E45833 E45836 Leaf Extract
 /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (Logic.eq_refl true:32<=65))!(low_low _ (leqnn 32))in Word.
 have LeafWidth:size(SLLWArithmeticFacts.SLLWArithmeticFacts.unword(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=64 by rewrite /SLLWArithmeticFacts.SLLWArithmeticFacts.unword size_low.
 rewrite(SLLWArithmeticFacts.SLLWArithmeticFacts.low_zext_le 32 1 (SLLWArithmeticFacts.SLLWArithmeticFacts.unword(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ltac:(rewrite LeafWidth;reflexivity))in Word.
 have WordFit:Store.acc 45812%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(SLLWArithmeticFacts.SLLWArithmeticFacts.unword(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
 { rewrite Word. symmetry. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply Word32SignExtensionFacts.Word32SignExtensionFacts.width. }
 rewrite(output_low view)E45568 E45741 WordFit !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent low_padded.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply Word32SignExtensionFacts.Word32SignExtensionFacts.width.
Qed.
End DUTSLLWOutput.
