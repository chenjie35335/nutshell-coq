From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane MemoryQueueControlBindings RFWriteCone LoExpressionFacts MemoryQueueOccupancy MemoryQueueStateBindings.
Module MemoryQueueControlStep.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma value_unary op e store te :
 firrtl.LoCircuit.LoCircuit.value (@Eprim_unop VarOrder.T op e) store te =
 LoFirrtl.eunop_op op (LoFirrtl.type_of_fexpr e te) (firrtl.LoCircuit.LoCircuit.value e store te).
Proof.
 unfold firrtl.LoCircuit.LoCircuit.value. simpl.
 have [word Eval] := expression_without_memory_preserves_register_store e Store.empty store te.
 by rewrite Eval.
Qed.
Lemma value_constant typ word store te :
 firrtl.LoCircuit.LoCircuit.value (@Econst VarOrder.T typ word) store te =
 match typ with Fuint width => zext (width-size word) word
 | Fsint width => sext (width-size word) word | _ => word end.
Proof. destruct typ; reflexivity. Qed.
Ltac control_member := apply MemoryQueueControlBindings.MemoryQueueControlBindings.member_pending;
 cbn [MemoryQueueControlBindings.MemoryQueueControlBindings.statements List.In]; tauto.
Ltac control_type := apply MemoryQueueControlBindings.MemoryQueueControlBindings.wire_type;
 cbn [MemoryQueueControlBindings.MemoryQueueControlBindings.wires List.In]; tauto.
Theorem load_combinational_control choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) e d f iv ready :
 Store.acc (9309%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::e] ->
 Store.acc (9307%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::d] ->
 Store.acc (9305%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::f] ->
 Store.acc (9294%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::iv] ->
 Store.acc (9290%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::ready] ->
 let enq_fire := (negb (MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f) && iv) in
 let deq_fire := (ready && negb (MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f)) in
 TE.vtyp (9308%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 TE.vtyp (9306%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 TE.vtyp (9304%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (9358%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::enq_fire] /\
 Store.acc (9360%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::deq_fire] /\
 Store.acc (9308%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::xorb e enq_fire] /\
 Store.acc (9306%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::xorb d deq_fire] /\
 Store.acc (9304%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::MemoryQueueOccupancy.MemoryQueueOccupancy.next_maybe_full f enq_fire deq_fire].
Proof.
 move=> Ve Vd Vf Vi Vr. cbn zeta.
 have T9309: TE.vtyp (9309%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have T9307: TE.vtyp (9307%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have T9305: TE.vtyp (9305%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have T9302: TE.vtyp (9302%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have T9300: TE.vtyp (9300%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have T9294: TE.vtyp (9294%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have T9290: TE.vtyp (9290%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have [T9351 E9351] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9351%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (9309%num)) (@Eref VarOrder.T (9307%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9351.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 in T9351.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9351.
 cbn [LoFirrtl.type_of_fexpr] in E9351.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?Ve ?Vd ?Vf ?Vi ?Vr in E9351.
 have [T9369 E9369] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9369%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (9305%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9369.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 in T9369.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9369.
 cbn [LoFirrtl.type_of_fexpr] in E9369.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 in E9369.
 have [T9354 E9354] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9354%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (9351%num)) (@Eref VarOrder.T (9369%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9354.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 in T9354.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9354.
 cbn [LoFirrtl.type_of_fexpr] in E9354.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 in E9354.
 have [T9353 E9353] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9353%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (9351%num)) (@Eref VarOrder.T (9305%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9353.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 in T9353.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9353.
 cbn [LoFirrtl.type_of_fexpr] in E9353.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 in E9353.
 have [T9346 E9346] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9346%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (9354%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9346.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 in T9346.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9346.
 cbn [LoFirrtl.type_of_fexpr] in E9346.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 in E9346.
 have [T9347 E9347] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9347%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (9353%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9347.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 in T9347.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9347.
 cbn [LoFirrtl.type_of_fexpr] in E9347.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 in E9347.
 have E9302 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9302%num) (9347%num) 1 ltac:(control_member) T9302.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E9302.
 rewrite E9347 in E9302.
 have E9300 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9300%num) (9346%num) 1 ltac:(control_member) T9300.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E9300.
 rewrite E9346 in E9300.
 have [T9366 E9366] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9366%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (9302%num)) (@Eref VarOrder.T (9294%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9366.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 in T9366.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9366.
 cbn [LoFirrtl.type_of_fexpr] in E9366.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 in E9366.
 have [T9362 E9362] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9362%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (9290%num)) (@Eref VarOrder.T (9300%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9362.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 in T9362.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9362.
 cbn [LoFirrtl.type_of_fexpr] in E9362.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 in E9362.
 have [T9367 E9367] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9367%num) (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (9309%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9367.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 in T9367.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9367.
 cbn [LoFirrtl.type_of_fexpr] in E9367.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 in E9367.
 have [T9365 E9365] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9365%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (9367%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9365.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 in T9365.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9365.
 cbn [LoFirrtl.type_of_fexpr] in E9365.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 ?E9367 in E9365.
 have [T9358 E9358] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9358%num) (@Eref VarOrder.T (9366%num)) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9358.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 in T9358.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9358.
 cbn [LoFirrtl.type_of_fexpr] in E9358.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 ?E9367 ?E9365 in E9358.
 have [T9357 E9357] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9357%num) (@Emux VarOrder.T (@Eref VarOrder.T (9358%num)) (@Eref VarOrder.T (9365%num)) (@Eref VarOrder.T (9309%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9357.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 in T9357.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9357.
 cbn [LoFirrtl.type_of_fexpr] in E9357.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 ?E9367 ?E9365 ?E9358 in E9357.
 have [T9363 E9363] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9363%num) (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (9307%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9363.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 in T9363.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9363.
 cbn [LoFirrtl.type_of_fexpr] in E9363.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 ?E9367 ?E9365 ?E9358 ?E9357 in E9363.
 have [T9361 E9361] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9361%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (9363%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9361.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 in T9361.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9361.
 cbn [LoFirrtl.type_of_fexpr] in E9361.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 ?E9367 ?E9365 ?E9358 ?E9357 ?E9363 in E9361.
 have [T9360 E9360] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9360%num) (@Eref VarOrder.T (9362%num)) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9360.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 in T9360.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9360.
 cbn [LoFirrtl.type_of_fexpr] in E9360.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 ?E9367 ?E9365 ?E9358 ?E9357 ?E9363 ?E9361 in E9360.
 have [T9356 E9356] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9356%num) (@Emux VarOrder.T (@Eref VarOrder.T (9360%num)) (@Eref VarOrder.T (9361%num)) (@Eref VarOrder.T (9307%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9356.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?T9360 in T9356.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9356.
 cbn [LoFirrtl.type_of_fexpr] in E9356.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?T9360 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 ?E9367 ?E9365 ?E9358 ?E9357 ?E9363 ?E9361 ?E9360 in E9356.
 have [T9359 E9359] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9359%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (9358%num)) (@Eref VarOrder.T (9360%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9359.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?T9360 ?T9356 in T9359.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9359.
 cbn [LoFirrtl.type_of_fexpr] in E9359.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?T9360 ?T9356 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 ?E9367 ?E9365 ?E9358 ?E9357 ?E9363 ?E9361 ?E9360 ?E9356 in E9359.
 have [T9355 E9355] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9355%num) (@Emux VarOrder.T (@Eref VarOrder.T (9359%num)) (@Eref VarOrder.T (9358%num)) (@Eref VarOrder.T (9305%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9355.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?T9360 ?T9356 ?T9359 in T9355.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9355.
 cbn [LoFirrtl.type_of_fexpr] in E9355.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?T9360 ?T9356 ?T9359 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 ?E9367 ?E9365 ?E9358 ?E9357 ?E9363 ?E9361 ?E9360 ?E9356 ?E9359 in E9355.
 have [T9308 E9308] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9308%num) (@Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: false]) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (9357%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9308.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?T9360 ?T9356 ?T9359 ?T9355 in T9308.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9308.
 cbn [LoFirrtl.type_of_fexpr] in E9308.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?T9360 ?T9356 ?T9359 ?T9355 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 ?E9367 ?E9365 ?E9358 ?E9357 ?E9363 ?E9361 ?E9360 ?E9356 ?E9359 ?E9355 in E9308.
 have [T9306 E9306] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9306%num) (@Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: false]) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (9356%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9306.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?T9360 ?T9356 ?T9359 ?T9355 ?T9308 in T9306.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9306.
 cbn [LoFirrtl.type_of_fexpr] in E9306.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?T9360 ?T9356 ?T9359 ?T9355 ?T9308 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 ?E9367 ?E9365 ?E9358 ?E9357 ?E9363 ?E9361 ?E9360 ?E9356 ?E9359 ?E9355 ?E9308 in E9306.
 have [T9304 E9304] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9304%num) (@Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: false]) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (9355%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9304.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?T9360 ?T9356 ?T9359 ?T9355 ?T9308 ?T9306 in T9304.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9304.
 cbn [LoFirrtl.type_of_fexpr] in E9304.
 rewrite ?T9309 ?T9307 ?T9305 ?T9302 ?T9300 ?T9294 ?T9290 ?T9351 ?T9369 ?T9354 ?T9353 ?T9346 ?T9347 ?T9366 ?T9362 ?T9367 ?T9365 ?T9358 ?T9357 ?T9363 ?T9361 ?T9360 ?T9356 ?T9359 ?T9355 ?T9308 ?T9306 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9351 ?E9369 ?E9354 ?E9353 ?E9346 ?E9347 ?E9302 ?E9300 ?E9366 ?E9362 ?E9367 ?E9365 ?E9358 ?E9357 ?E9363 ?E9361 ?E9360 ?E9356 ?E9359 ?E9355 ?E9308 ?E9306 in E9304.
 destruct e,d,f,iv,ready; repeat split;
 first [exact T9308|exact T9306|exact T9304|exact E9358|exact E9360|exact E9308|exact E9306|exact E9304].
Qed.
Print Assumptions load_combinational_control.
Theorem store_combinational_control choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) e d f iv ready :
 Store.acc (9226%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::e] ->
 Store.acc (9224%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::d] ->
 Store.acc (9222%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::f] ->
 Store.acc (9211%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::iv] ->
 Store.acc (9207%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::ready] ->
 let enq_fire := (negb (MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f) && iv) in
 let deq_fire := (ready && negb (MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f)) in
 TE.vtyp (9225%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 TE.vtyp (9223%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 TE.vtyp (9221%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (9275%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::enq_fire] /\
 Store.acc (9277%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::deq_fire] /\
 Store.acc (9225%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::xorb e enq_fire] /\
 Store.acc (9223%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::xorb d deq_fire] /\
 Store.acc (9221%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::MemoryQueueOccupancy.MemoryQueueOccupancy.next_maybe_full f enq_fire deq_fire].
Proof.
 move=> Ve Vd Vf Vi Vr. cbn zeta.
 have T9226: TE.vtyp (9226%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have T9224: TE.vtyp (9224%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have T9222: TE.vtyp (9222%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have T9219: TE.vtyp (9219%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have T9217: TE.vtyp (9217%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have T9211: TE.vtyp (9211%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have T9207: TE.vtyp (9207%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by control_type.
 have [T9268 E9268] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9268%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (9226%num)) (@Eref VarOrder.T (9224%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9268.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 in T9268.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9268.
 cbn [LoFirrtl.type_of_fexpr] in E9268.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?Ve ?Vd ?Vf ?Vi ?Vr in E9268.
 have [T9286 E9286] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9286%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (9222%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9286.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 in T9286.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9286.
 cbn [LoFirrtl.type_of_fexpr] in E9286.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 in E9286.
 have [T9271 E9271] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9271%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (9268%num)) (@Eref VarOrder.T (9286%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9271.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 in T9271.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9271.
 cbn [LoFirrtl.type_of_fexpr] in E9271.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 in E9271.
 have [T9270 E9270] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9270%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (9268%num)) (@Eref VarOrder.T (9222%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9270.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 in T9270.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9270.
 cbn [LoFirrtl.type_of_fexpr] in E9270.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 in E9270.
 have [T9263 E9263] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9263%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (9271%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9263.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 in T9263.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9263.
 cbn [LoFirrtl.type_of_fexpr] in E9263.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 in E9263.
 have [T9264 E9264] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9264%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (9270%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9264.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 in T9264.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9264.
 cbn [LoFirrtl.type_of_fexpr] in E9264.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 in E9264.
 have E9219 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9219%num) (9264%num) 1 ltac:(control_member) T9219.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E9219.
 rewrite E9264 in E9219.
 have E9217 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9217%num) (9263%num) 1 ltac:(control_member) T9217.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E9217.
 rewrite E9263 in E9217.
 have [T9283 E9283] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9283%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (9219%num)) (@Eref VarOrder.T (9211%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9283.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 in T9283.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9283.
 cbn [LoFirrtl.type_of_fexpr] in E9283.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 in E9283.
 have [T9279 E9279] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9279%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (9207%num)) (@Eref VarOrder.T (9217%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9279.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 in T9279.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9279.
 cbn [LoFirrtl.type_of_fexpr] in E9279.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 in E9279.
 have [T9284 E9284] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9284%num) (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (9226%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9284.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 in T9284.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9284.
 cbn [LoFirrtl.type_of_fexpr] in E9284.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 in E9284.
 have [T9282 E9282] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9282%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (9284%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9282.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 in T9282.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9282.
 cbn [LoFirrtl.type_of_fexpr] in E9282.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 ?E9284 in E9282.
 have [T9275 E9275] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9275%num) (@Eref VarOrder.T (9283%num)) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9275.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 in T9275.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9275.
 cbn [LoFirrtl.type_of_fexpr] in E9275.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 ?E9284 ?E9282 in E9275.
 have [T9274 E9274] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9274%num) (@Emux VarOrder.T (@Eref VarOrder.T (9275%num)) (@Eref VarOrder.T (9282%num)) (@Eref VarOrder.T (9226%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9274.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 in T9274.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9274.
 cbn [LoFirrtl.type_of_fexpr] in E9274.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 ?E9284 ?E9282 ?E9275 in E9274.
 have [T9280 E9280] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9280%num) (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (9224%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9280.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 in T9280.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9280.
 cbn [LoFirrtl.type_of_fexpr] in E9280.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 ?E9284 ?E9282 ?E9275 ?E9274 in E9280.
 have [T9278 E9278] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9278%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (9280%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9278.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 in T9278.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9278.
 cbn [LoFirrtl.type_of_fexpr] in E9278.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 ?E9284 ?E9282 ?E9275 ?E9274 ?E9280 in E9278.
 have [T9277 E9277] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9277%num) (@Eref VarOrder.T (9279%num)) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9277.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 in T9277.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9277.
 cbn [LoFirrtl.type_of_fexpr] in E9277.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 ?E9284 ?E9282 ?E9275 ?E9274 ?E9280 ?E9278 in E9277.
 have [T9273 E9273] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9273%num) (@Emux VarOrder.T (@Eref VarOrder.T (9277%num)) (@Eref VarOrder.T (9278%num)) (@Eref VarOrder.T (9224%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9273.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?T9277 in T9273.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9273.
 cbn [LoFirrtl.type_of_fexpr] in E9273.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?T9277 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 ?E9284 ?E9282 ?E9275 ?E9274 ?E9280 ?E9278 ?E9277 in E9273.
 have [T9276 E9276] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9276%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (9275%num)) (@Eref VarOrder.T (9277%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9276.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?T9277 ?T9273 in T9276.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9276.
 cbn [LoFirrtl.type_of_fexpr] in E9276.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?T9277 ?T9273 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 ?E9284 ?E9282 ?E9275 ?E9274 ?E9280 ?E9278 ?E9277 ?E9273 in E9276.
 have [T9272 E9272] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9272%num) (@Emux VarOrder.T (@Eref VarOrder.T (9276%num)) (@Eref VarOrder.T (9275%num)) (@Eref VarOrder.T (9222%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9272.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?T9277 ?T9273 ?T9276 in T9272.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9272.
 cbn [LoFirrtl.type_of_fexpr] in E9272.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?T9277 ?T9273 ?T9276 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 ?E9284 ?E9282 ?E9275 ?E9274 ?E9280 ?E9278 ?E9277 ?E9273 ?E9276 in E9272.
 have [T9225 E9225] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9225%num) (@Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: false]) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (9274%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9225.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?T9277 ?T9273 ?T9276 ?T9272 in T9225.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9225.
 cbn [LoFirrtl.type_of_fexpr] in E9225.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?T9277 ?T9273 ?T9276 ?T9272 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 ?E9284 ?E9282 ?E9275 ?E9274 ?E9280 ?E9278 ?E9277 ?E9273 ?E9276 ?E9272 in E9225.
 have [T9223 E9223] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9223%num) (@Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: false]) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (9273%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9223.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?T9277 ?T9273 ?T9276 ?T9272 ?T9225 in T9223.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9223.
 cbn [LoFirrtl.type_of_fexpr] in E9223.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?T9277 ?T9273 ?T9276 ?T9272 ?T9225 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 ?E9284 ?E9282 ?E9275 ?E9274 ?E9280 ?E9278 ?E9277 ?E9273 ?E9276 ?E9272 ?E9225 in E9223.
 have [T9221 E9221] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9221%num) (@Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: false]) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (9272%num))) ltac:(control_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T9221.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?T9277 ?T9273 ?T9276 ?T9272 ?T9225 ?T9223 in T9221.
 rewrite ?value_binary ?value_unary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E9221.
 cbn [LoFirrtl.type_of_fexpr] in E9221.
 rewrite ?T9226 ?T9224 ?T9222 ?T9219 ?T9217 ?T9211 ?T9207 ?T9268 ?T9286 ?T9271 ?T9270 ?T9263 ?T9264 ?T9283 ?T9279 ?T9284 ?T9282 ?T9275 ?T9274 ?T9280 ?T9278 ?T9277 ?T9273 ?T9276 ?T9272 ?T9225 ?T9223 ?Ve ?Vd ?Vf ?Vi ?Vr ?E9268 ?E9286 ?E9271 ?E9270 ?E9263 ?E9264 ?E9219 ?E9217 ?E9283 ?E9279 ?E9284 ?E9282 ?E9275 ?E9274 ?E9280 ?E9278 ?E9277 ?E9273 ?E9276 ?E9272 ?E9225 ?E9223 in E9221.
 destruct e,d,f,iv,ready; repeat split;
 first [exact T9225|exact T9223|exact T9221|exact E9275|exact E9277|exact E9225|exact E9223|exact E9221].
Qed.
Print Assumptions store_combinational_control.
Theorem lane_next_from_control {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) l bit :
 TE.vtyp (MemoryQueueStateBindings.MemoryQueueStateBindings.next_node l) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.next_node l) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit] ->
 Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reg l) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 [::if is_zero (Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reset l) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) then bit else false].
Proof.
 move=> Typ Bits.
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view
 (MemoryQueueStateBindings.MemoryQueueStateBindings.reg l) 1
 (MemoryQueueStateBindings.MemoryQueueStateBindings.clock l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_prefix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_suffix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_prefix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_suffix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_body l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_split l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_split l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.reg_member l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_before l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_after l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_after l).
 cbn [MemoryQueueStateBindings.MemoryQueueStateBindings.drive_body
 LoFormalExpr.LoFormalExpr.formal_value LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr] in Value.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in Value.
 rewrite Typ Bits in Value.
 destruct (is_zero (Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reset l)
 (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))) eqn:Normal; rewrite Normal in Value;
 inversion Value; subst word; rewrite Next; reflexivity.
Qed.
Print Assumptions lane_next_from_control.
End MemoryQueueControlStep.
