From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTALUBitwise64LocalFacts DUTALUBitwise64Bindings LoExpressionFacts ParameterizedRFTransitionCone.
Module DUTALUBitwise64LocalOutput.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member := apply DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.pending;cbn [DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.statements List.In];tauto.
Ltac type64 := apply DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.type64;cbn [DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.targets64 List.In];tauto.
Ltac type65 := apply DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.type65;cbn [DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.targets65 List.In];tauto.
Lemma leaf_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 Store.acc (DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.calculate op
 (Store.acc (41619%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc (41618%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have Left:TE.vtyp (41619%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by type64.
 have Right:TE.vtyp (41618%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by type64.
 destruct op.
 - have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (45810%num) _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45810%num) (@Eprim_binop VarOrder.T Bxor (@Eref VarOrder.T (41619%num)) (@Eref VarOrder.T (41618%num))) ltac:(member)) erefl.
   rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
   rewrite Left Right !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn [LoFirrtl.ebinop_op] in Value.
   rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value. exact Value.
 - have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (45826%num) _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45826%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41619%num)) (@Eref VarOrder.T (41618%num))) ltac:(member)) erefl.
   rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
   rewrite Left Right !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn [LoFirrtl.ebinop_op] in Value.
   rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value. exact Value.
 - have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (45823%num) _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45823%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41619%num)) (@Eref VarOrder.T (41618%num))) ltac:(member)) erefl.
   rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
   rewrite Left Right !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn [LoFirrtl.ebinop_op] in Value.
   rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value. exact Value.
Qed.
Lemma mux_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink control left right bit :
 List.In (@Snode VarOrder.T sink (@Emux VarOrder.T (@Eref VarOrder.T control) (@Eref VarOrder.T left) (@Eref VarOrder.T right))) DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.statements ->
 TE.vtyp left (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 -> TE.vtyp right (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65 ->
 Store.acc control (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit] ->
 Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (if bit then zext 1 (Store.acc left (ActualRegisterLane.ActualRegisterLane.lane_store view)) else Store.acc right (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Left Right Control.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.pending _ Member)) erefl.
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
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 Store.acc (41617%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.tag op) ->
 Store.acc (41695%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.calculate op
 (Store.acc (41619%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc (41618%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=> Selected.
 have Leaf:=leaf_value view op.
 have Control45832:=DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_value view op (45832%num) (match op with DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.XorOp=>true|_=>false end) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45828:=mux_value view (45828%num) (45832%num) (45810%num) (45831%num) (match op with DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.XorOp=>true|_=>false end)
 ltac:(cbn [DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45832.
 have Control45830:=DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_value view op (45830%num) (false) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45825:=mux_value view (45825%num) (45830%num) (45829%num) (45828%num) (false)
 ltac:(cbn [DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45830.
 have Control45827:=DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_value view op (45827%num) (match op with DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.OrOp=>true|_=>false end) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45822:=mux_value view (45822%num) (45827%num) (45826%num) (45825%num) (match op with DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.OrOp=>true|_=>false end)
 ltac:(cbn [DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45827.
 have Control45824:=DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_value view op (45824%num) (match op with DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.AndOp=>true|_=>false end) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45818:=mux_value view (45818%num) (45824%num) (45823%num) (45822%num) (match op with DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.AndOp=>true|_=>false end)
 ltac:(cbn [DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45824.
 have Control45820:=DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_value view op (45820%num) (false) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45811:=mux_value view (45811%num) (45820%num) (45819%num) (45818%num) (false)
 ltac:(cbn [DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45820.
 have Control45813:=DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_value view op (45813%num) (false) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45741:=mux_value view (45741%num) (45813%num) (45812%num) (45811%num) (false)
 ltac:(cbn [DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45813.
 have Control45637:=DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_value view op (45637%num) (false) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45568:=mux_value view (45568%num) (45637%num) (45742%num) (45741%num) (false)
 ltac:(cbn [DUTALUBitwise64Bindings.DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45637.
 rewrite (output_low view) E45568 E45741 E45811 E45818 E45822 E45825 E45828.
 destruct op;cbn [DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.leaf DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.calculate] in Leaf |- *;
 rewrite Leaf !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent low_padded;reflexivity.
Qed.
Print Assumptions selected_output.
End DUTALUBitwise64LocalOutput.
