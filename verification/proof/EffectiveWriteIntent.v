From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 EffectiveWriteIntentBindings WBUControlFields WBUControlBindings
 RFWriteCone LoExpressionFacts ParameterizedRFTransitionCone.
Module EffectiveWriteIntent.
Module B := EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module C := LoCircuit.LoCircuit.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member := apply B.control_equation_pending; cbn [B.control_equation_statements List.In]; tauto.
Ltac ex_type := first [apply B.field_type; cbn [B.fields List.In]; tauto |
 apply B.target_type; cbn [B.targets List.In]; tauto].
Ltac wb_type := apply WBUControlFields.WBUControlFields.control_type;
 cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto.
Lemma width_one_bit (word:bits) : size word = 1 -> exists bit, word = [::bit].
Proof.
 destruct word as [|b [|c rest]]; cbn; move=> Width; try discriminate.
 exists b. reflexivity.
Qed.
Lemma node_bit {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) sink body :
 List.In (@Snode VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 TE.vtyp sink (V.view_types view) = Fuint 1 ->
 exists bit, Store.acc sink (L.lane_store view) = [::bit].
Proof.
 move=> Member Typ.
 have [NodeType [word [Value Sink]]] := V.view_nodes view sink body Member.
 apply width_one_bit. by rewrite Sink -NodeType Typ P.fit_uint_low size_low.
Qed.
Lemma connection_bit {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) sink source :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) (C.pending lo_module_0_stmts) ->
 TE.vtyp sink (V.view_types view) = Fuint 1 ->
 exists bit, Store.acc sink (L.lane_store view) = [::bit].
Proof.
 move=> Member Typ.
 have Equation := L.lane_reference_connection view sink source 1 Member Typ.
 apply width_one_bit. by rewrite Equation P.fit_uint_low size_low.
Qed.
Lemma band_value {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) sink left right lb rb :
 List.In (@Snode VarOrder.T sink (@Eprim_binop VarOrder.T Band
   (@Eref VarOrder.T left) (@Eref VarOrder.T right))) (C.pending lo_module_0_stmts) ->
 TE.vtyp left (V.view_types view) = Fuint 1 ->
 TE.vtyp right (V.view_types view) = Fuint 1 ->
 Store.acc left (L.lane_store view) = [::lb] ->
 Store.acc right (L.lane_store view) = [::rb] ->
 Store.acc sink (L.lane_store view) = [::lb && rb].
Proof.
 move=> Member LeftType RightType Left Right.
 have Equation := V.view_nodes view sink _ Member.
 have [_ Sink] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (V.view_types view) (L.lane_store view) _ _ Equation Logic.eq_refl.
 rewrite value_binary in Sink. cbn [LoFirrtl.type_of_fexpr] in Sink.
 rewrite LeftType RightType !RFWriteCone.RFWriteCone.value_ref Left Right in Sink.
 destruct lb,rb; exact Sink.
Qed.
(* The suppression masks stay arbitrary.  Effective write cannot create an
   intent absent from the raw decoder control, including exceptional cases. *)
Theorem ex_effective_implies_raw {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (41698%num) (L.lane_store view) = [::true] ->
 Store.acc (7963%num) (L.lane_store view) = [::true].
Proof.
 have [raw Raw] := connection_bit view (7963%num) (7588%num) ltac:(member) ltac:(ex_type).
 have [lsu Mask1] := node_bit view (41789%num)
   (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41791%num)) (@Eref VarOrder.T (41790%num)))
   ltac:(member) ltac:(ex_type).
 have [csr Mask2] := node_bit view (41784%num)
   (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41786%num))
     (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member) ltac:(ex_type).
 have First := band_value view (41785%num) (7963%num) (41789%num) raw lsu
   ltac:(member) ltac:(ex_type) ltac:(ex_type) Raw Mask1.
 have Final := band_value view (41698%num) (41785%num) (41784%num) (raw && lsu) csr
   ltac:(member) ltac:(ex_type) ltac:(ex_type) First Mask2.
 move=> Effective. rewrite Raw. rewrite Effective in Final.
 destruct raw,lsu,csr; cbn in Final; congruence.
Qed.
Theorem wb_qualified_write {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (8029%num) (L.lane_store view) =
 [:: (~~ is_zero (Store.acc (7875%num) (L.lane_store view))) &&
     (~~ is_zero (Store.acc (7921%num) (L.lane_store view)))].
Proof.
 have [payload Payload] := connection_bit view (7875%num) (7476%num) ltac:(member) ltac:(wb_type).
 have [valid Valid] := connection_bit view (7921%num) (7568%num) ltac:(member) ltac:(wb_type).
 have And := band_value view (8611%num) (7875%num) (7921%num) payload valid
   ltac:(member) ltac:(wb_type) ltac:(wb_type) Payload Valid.
 have C0 := L.lane_reference_connection view (8028%num) (8611%num) 1 ltac:(member) ltac:(wb_type).
 have C1 := L.lane_reference_connection view (8029%num) (8028%num) 1 ltac:(member) ltac:(wb_type).
 rewrite C1 C0 And Payload Valid.
 by destruct payload,valid.
Qed.
Theorem wb_qualified_write_iff {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (8029%num) (L.lane_store view) = [::true] <->
 Store.acc (7875%num) (L.lane_store view) = [::true] /\
 Store.acc (7921%num) (L.lane_store view) = [::true].
Proof.
 have [payload Payload] := connection_bit view (7875%num) (7476%num) ltac:(member) ltac:(wb_type).
 have [valid Valid] := connection_bit view (7921%num) (7568%num) ltac:(member) ltac:(wb_type).
 rewrite (wb_qualified_write view) Payload Valid.
 destruct payload,valid; cbn; intuition discriminate.
Qed.
Print Assumptions ex_effective_implies_raw.
Print Assumptions wb_qualified_write.
Print Assumptions wb_qualified_write_iff.
End EffectiveWriteIntent.
