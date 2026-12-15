From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MDUMultiplierOutputSelectionBindings MDUMultiplierIsDivRegister ActualFlatEdgeView ActualRegisterLane NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone LoExpressionFacts EffectiveWriteIntent MscratchWriteOwnerSignal.
Module MDUMultiplierOutputSelection.




Definition base_ids:seq VarOrder.T:=[::44383%num;44402%num;44422%num;44409%num;41740%num;41551%num;44423%num;44420%num;44412%num].
Definition ids:seq VarOrder.T:=44382%num::44443%num::base_ids.
Definition fields:=map(fun id=>(id,Fuint 1))base_ids.
Definition checked_types:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma types_certificate:checked_types=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Lemma field_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id ids ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. cbn[ids base_ids List.In]in Member. destruct Member as[Equal|[Equal|Member]].
 - subst id. have[TypeEq _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44382%num _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44382%num(@Eprim_unop VarOrder.T(Uextr 2 2)(@Eref VarOrder.T 41547%num))ltac:(apply NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.pending;cbn[NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto))Logic.eq_refl.
   exact TypeEq.
 - subst id. have[TypeEq _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44443%num _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44443%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44382%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(apply NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.pending;cbn[NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto))Logic.eq_refl.
   exact TypeEq.
 - destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
   have Check:=types_certificate. unfold checked_types in Check. rewrite Run in Check.
   have FieldMember:List.In(id,Fuint 1)fields.
   { exact(@List.in_map VarOrder.T (VarOrder.T*fgtyp)(fun x=>(x,Fuint 1))base_ids id Member). }
   have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check FieldMember.
   move/eqP:Found=>Found. exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id(Fuint 1)Found).
Qed.
Ltac member:=apply NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.pending;cbn[NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto.
Ltac typ:=apply field_type;cbn[ids base_ids List.In];tauto.
Lemma fit_bit bit:LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit].
Proof. by destruct bit. Qed.
Lemma bit_of_fit word:exists bit,LoCircuit.LoCircuit.fit(Fuint 1)word=[::bit].
Proof.
 apply EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit.
 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma band_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)sink left right:
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T left)(@Eref VarOrder.T right)))NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements ->
 List.In left ids ->List.In right ids ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Member LT RT. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.pending _ Member))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(field_type view left LT)(field_type view right RT)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(zext 0(Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(zext 0(Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))))in Value.
 by rewrite !zext0 in Value.
Qed.
Lemma mux_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)sink condition left right:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T condition)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements ->
 List.In left ids ->List.In right ids ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if ~~is_zero(Store.acc condition(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member LT RT. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.pending _ Member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(field_type view left LT)(field_type view right RT)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in Value. exact Value.
Qed.
Section View.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma request_port:Store.acc 41551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 41550%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41551%num 41550%num 1 ltac:(member)ltac:(typ)). Qed.
Lemma ready_port:Store.acc 44422%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44422%num 44902%num 1 ltac:(member)ltac:(typ)). Qed.
Lemma input_port:Store.acc 44402%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44401%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44402%num 44401%num 1 ltac:(member)ltac:(typ)). Qed.
Lemma unit_ready_port:Store.acc 44409%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44408%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44409%num 44408%num 1 ltac:(member)ltac:(typ)). Qed.
Lemma output_port:Store.acc 41740%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44407%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41740%num 44407%num 1 ltac:(member)ltac:(typ)). Qed.
Lemma actual_is_div:Store.acc 44382%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 2 2(Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44382%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44382%num(@Eprim_unop VarOrder.T(Uextr 2 2)(@Eref VarOrder.T 41547%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 44382%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 2 2(Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 exact Value.
Qed.
Lemma div_bit:exists bit,Store.acc 44382%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof. rewrite actual_is_div. exact(bit_of_fit _). Qed.
Lemma inverse_div bit:Store.acc 44382%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit] ->Store.acc 44443%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~bit].
Proof.
 move=>Div. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44443%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44443%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44382%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(field_type view 44382%num ltac:(cbn[ids base_ids List.In];tauto))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Div in Value.
 rewrite Value. by destruct bit.
Qed.
Lemma output_from_selector_false:Store.acc 44421%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41740%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Selector. have Out:=mux_value view 44407%num 44421%num 44420%num 44412%num ltac:(cbn[NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto).
 rewrite output_port Out Selector. change(LoCircuit.LoCircuit.fit(Fuint 1)(LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Theorem request_off_input_off:is_zero(Store.acc 41551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 44402%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Quiet. apply(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 44402%num 44401%num ltac:(member)).
 exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 44401%num 41551%num 44443%num ltac:(member)Quiet).
Qed.
Theorem accepted_input_fields:is_zero(Store.acc 44894%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\ Store.acc 44422%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\ Store.acc 44382%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Active. have[req ReqFit]:=bit_of_fit(Store.acc 41550%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Req:Store.acc 41551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::req] by rewrite request_port ReqFit.
 have[ready ReadyFit]:=bit_of_fit(Store.acc 44902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Ready:Store.acc 44422%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::ready]by rewrite ready_port ReadyFit.
 have[div Div]:=div_bit. have Inverse:=inverse_div div Div.
 have InputNode:=band_value view 44401%num 41551%num 44443%num ltac:(cbn[NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto).
 have Input:Store.acc 44402%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::req&& ~~div].
 { rewrite input_port InputNode Req Inverse. by destruct req,div. }
 have FireNode:=band_value view 44894%num 44422%num 44402%num ltac:(cbn[NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto).
 rewrite FireNode Ready Input in Active.
 have[ReqTrue[ReadyTrue DivFalse]]:req=true /\ready=true /\div=false.
 { destruct req,ready,div;cbn in Active;try discriminate Active;repeat split;reflexivity. }
 subst req;subst ready;subst div.
 exact(conj Req(conj Ready Div)).
Qed.
Theorem accepted_is_mul:is_zero(Store.acc 44894%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 44382%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof. move=>Active. exact(proj2(proj2(accepted_input_fields Active))). Qed.
Theorem accepted_output_selected:is_zero(Store.acc 44894%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41740%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Req[Ready Div]]:=accepted_input_fields Active.
 have ReadyNode:=mux_value view 44408%num 44382%num 44423%num 44422%num ltac:(cbn[NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto).
 have UnitReady:Store.acc 44409%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by rewrite unit_ready_port ReadyNode Div Ready.
 have UnitFireNode:=band_value view 44424%num 44409%num 41551%num ltac:(cbn[NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto).
 have UnitFire:Store.acc 44424%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by rewrite UnitFireNode UnitReady Req.
 have SelectorNode:=mux_value view 44421%num 44424%num 44382%num 44383%num ltac:(cbn[NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto).
 apply output_from_selector_false. by rewrite SelectorNode UnitFire Div.
Qed.
Theorem two_false_output_selected:Store.acc 44382%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 44383%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41740%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Current Previous. apply output_from_selector_false.
 have SelectorNode:=mux_value view 44421%num 44424%num 44382%num 44383%num ltac:(cbn[NutProof.MDUMultiplierOutputSelectionBindings.MDUMultiplierOutputSelectionBindings.statements List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto)ltac:(cbn[ids base_ids List.In];tauto).
 rewrite SelectorNode Current Previous. by case:(is_zero _).
Qed.
End View.
Theorem consecutive_output_selected choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 44382%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::false] ->Store.acc 44382%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false] ->
 Store.acc 41740%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)).
Proof.
 move=>Previous Current. have Carry:=MDUMultiplierIsDivRegister.MDUMultiplierIsDivRegister.actual_current choices p0 p1 older i0 s0 i1 s1 v0 v1.
 rewrite Previous fit_bit in Carry. exact(two_false_output_selected v1 Current Carry).
Qed.
Theorem function_same_is_div {choices0 p0 older0 i0 s0 choices1 p1 older1 i1 s1}
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices0 p0 older0 i0 s0)(v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices1 p1 older1 i1 s1):
 Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) ->
 Store.acc 44382%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44382%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof. move=>Same. by rewrite(actual_is_div v0)(actual_is_div v1)Same. Qed.
Print Assumptions function_same_is_div.
Print Assumptions accepted_is_mul.
Print Assumptions request_off_input_off.
Print Assumptions accepted_input_fields.
Print Assumptions accepted_output_selected.
Print Assumptions consecutive_output_selected.
End MDUMultiplierOutputSelection.
