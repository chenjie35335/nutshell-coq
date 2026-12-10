From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CSRRetainedPageFaultCancelBindings DUTMemoryRequestPipelineReturnStep NutCoreValidIfEdgeTypes BooleanNodeZero.
Module CSRRetainedPageFaultCancelControl.
Definition checked_port:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>TE.find 76%num table==Some(Fuint 1)|None=>false end.
Lemma port_certificate:checked_port=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma port_type:TE.vtyp 76%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=port_certificate. unfold checked_port in Check. rewrite Run in Check. move/eqP:Check=>Check.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run 76%num(Fuint 1)Check).
Qed.
Theorem actual_flush_off:Store.acc 3604%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have[word[Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 76%num(@Econst VarOrder.T(Fuint 1)[::false])ltac:(apply CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.pending;cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto).
 change(Some[::false]=Some word)in Value. inversion Value;subst word.
 rewrite port_type in Sink.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3604%num 76%num 1 ltac:(apply CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.pending;cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto)(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3604 view).
 by rewrite Alias Sink.
Qed.
Lemma node_mux_zero sink guard lhs rhs:
 LoFirrtl.type_of_fexpr lhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 LoFirrtl.type_of_fexpr rhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 LoCircuit.LoCircuit.value lhs(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=[::false] ->
 LoCircuit.LoCircuit.value rhs(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=[::false] ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)lhs rhs))CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements ->
 TE.vtyp sink(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>LT RT LV RV Member.
 have Free:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.free_bodies Member.
 change(LoFormalExpr.LoFormalExpr.invalid_free(@Emux VarOrder.T(@Eref VarOrder.T guard)lhs rhs)=true)in Free.
 have[Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.pending _ Member))Free.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite LT RT in Typ,Value. rewrite LV RV in Value.
 split;first exact Typ.
 rewrite !zext0 if_same in Value. exact Value.
Qed.
Lemma node_mux_false sink guard lhs rhs:
 LoFirrtl.type_of_fexpr lhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 LoFirrtl.type_of_fexpr rhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 LoCircuit.LoCircuit.value rhs(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=[::false] ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)lhs rhs))CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements ->
 TE.vtyp sink(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>LT RT Guard RV Member.
 have Free:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.free_bodies Member.
 change(LoFormalExpr.LoFormalExpr.invalid_free(@Emux VarOrder.T(@Eref VarOrder.T guard)lhs rhs)=true)in Free.
 have[Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.pending _ Member))Free.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite LT RT in Typ,Value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard RV in Value.
 split;first exact Typ. rewrite is_zero_singleton negbK /= ?zext0 in Value. exact Value.
Qed.
Theorem raw_preserves_zero:
 Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 TE.vtyp 4285%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 4285%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Held.
 have THeld:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4286 view. have TFlush:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3604 view.
 have Flush:=actual_flush_off.
 have[T5221 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5221%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 4298%num)(@Econst VarOrder.T(Fuint 3)[::false;false;false]))ltac:(apply CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.pending;cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 5221%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T5221.
 have Z5220:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::]_ _ 5220%num 3604%num 5221%num TFlush T5221(or_introl Flush)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5220%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3604%num)(@Eref VarOrder.T 5221%num))ltac:(apply CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.pending;cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto)).
 have[T5217 Z5217]:=node_mux_false 5217%num 5220%num(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 4286%num)Logic.eq_refl THeld Z5220 Held ltac:(cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto).
 have[T5078 Z5078]:=node_mux_zero 5078%num 5218%num(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 5217%num)Logic.eq_refl T5217 Logic.eq_refl Z5217 ltac:(cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto).
 have[T5202 Z5202]:=node_mux_zero 5202%num 5204%num(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 5078%num)Logic.eq_refl T5078 Logic.eq_refl Z5078 ltac:(cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto).
 have[T5037 Z5037]:=node_mux_zero 5037%num 5199%num(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 5202%num)Logic.eq_refl T5202 Logic.eq_refl Z5202 ltac:(cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto).
 have[T5055 Z5055]:=node_mux_zero 5055%num 5005%num(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 5078%num)Logic.eq_refl T5078 Logic.eq_refl Z5078 ltac:(cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto).
 have[T5068 Z5068]:=node_mux_zero 5068%num 5093%num(@Eref VarOrder.T 5055%num)(@Eref VarOrder.T 5078%num)T5055 T5078 Z5055 Z5078 ltac:(cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto).
 have[T5067 Z5067]:=node_mux_zero 5067%num 5076%num(@Eref VarOrder.T 5055%num)(@Eref VarOrder.T 5078%num)T5055 T5078 Z5055 Z5078 ltac:(cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto).
 have[T5054 Z5054]:=node_mux_zero 5054%num 5059%num(@Eref VarOrder.T 5068%num)(@Eref VarOrder.T 5067%num)T5068 T5067 Z5068 Z5067 ltac:(cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto).
 have[T5036 Z5036]:=node_mux_zero 5036%num 5042%num(@Eref VarOrder.T 5055%num)(@Eref VarOrder.T 5054%num)T5055 T5054 Z5055 Z5054 ltac:(cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto).
 have[T4285 Z4285]:=node_mux_zero 4285%num 5017%num(@Eref VarOrder.T 5037%num)(@Eref VarOrder.T 5036%num)T5037 T5036 Z5037 Z5036 ltac:(cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto).
 exact(conj T4285 Z4285).
Qed.
Theorem next_preserves_zero:
 Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 4286%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>Held. have[Typ Raw]:=raw_preserves_zero Held.
 have Next:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush Typ.
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next.
 rewrite Next Raw. by case:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
End Actual.
Print Assumptions actual_flush_off.
Print Assumptions raw_preserves_zero.
Print Assumptions next_preserves_zero.
End CSRRetainedPageFaultCancelControl.
