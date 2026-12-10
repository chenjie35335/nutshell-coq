From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require MDUDividerCounterRegister MDUDividerStateGuards MDUDividerCounterDriverBindings NutCoreValidIfEdgeTypes TypeFlowCertificates MDUDividerSkipTypeBindings.
Module MDUDividerCounterDriver.
Definition fields:seq(VarOrder.T*fgtyp):=[::(44388%num,Fuint 64);(44497%num,Fuint 6);(44499%num,Fuint 65);(44501%num,Fuint 64);(44509%num,Fuint 3);(44392%num,Fuint 1);(44423%num,Fuint 1)].
Definition types_checked:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma types_certificate:types_checked=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Definition node_result:=TypeFlowCertificates.propagate_node_types MDUDividerSkipTypeBindings.MDUDividerSkipTypeBindings.statements(TypeFlowCertificates.frontier_type_table fields).
Lemma node_check7:TypeFlowCertificates.check_type_targets[::44530%num;44551%num;44543%num;44524%num;44496%num](Fuint 7)node_result=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_check6:TypeFlowCertificates.check_type_targets[::44539%num;44531%num;44529%num](Fuint 6)node_result=true.
Proof. vm_compute. reflexivity. Qed.
Local Transparent node_result.
Local Opaque MDUDividerSkipTypeBindings.MDUDividerSkipTypeBindings.statements NutCoreModel.lo_module_0_stmts.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id typ:List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Checked:=types_certificate. unfold types_checked in Checked. rewrite Run in Checked.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checked Member.
 move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Lemma node_type targets typ:
 TypeFlowCertificates.check_type_targets targets typ node_result=true ->
 forall id,List.In id targets ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Check. unfold node_result in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound fields MDUDividerSkipTypeBindings.MDUDividerSkipTypeBindings.statements targets typ(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=>[id t]Member. exact(field_type id t Member).
 - apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
   apply List.Forall_forall. move=>st Member.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ MDUDividerSkipTypeBindings.MDUDividerSkipTypeBindings.node_tags Member.
   have Pending:=MDUDividerSkipTypeBindings.MDUDividerSkipTypeBindings.pending st Member.
   destruct st;try discriminate Tag. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
 - exact Check.
Qed.
Lemma value_unary op e store types:
 LoCircuit.LoCircuit.value(@Eprim_unop VarOrder.T op e)store types=
 LoFirrtl.eunop_op op(LoFirrtl.type_of_fexpr e types)(LoCircuit.LoCircuit.value e store types).
Proof.
 unfold LoCircuit.LoCircuit.value. cbn[LoFirrtl.eval_fexpr].
 destruct(LoExpressionFacts.expression_without_memory_preserves_register_store e Store.empty store types)as[word E].
 rewrite E. reflexivity.
Qed.
Lemma next_from_raw reset:
 Store.acc 44393%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] ->
 Store.acc 44497%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if reset then zeros 6 else low 6(Store.acc 44496%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Reset.
 have RawType:=node_type _ _ node_check7 44496%num ltac:(cbn[List.In];tauto).
 rewrite(MDUDividerCounterRegister.MDUDividerCounterRegister.actual_next view).
 unfold MDUDividerCounterRegister.MDUDividerCounterRegister.driver_body.
 rewrite value_unary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux. cbn[LoFirrtl.type_of_fexpr].
 rewrite RawType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset.
 destruct reset;first reflexivity.
 rewrite is_zero_singleton negbK /= zext0. cbn[LoFirrtl.eunop_op].
 change(LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 44496%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=low 6(Store.acc 44496%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 rewrite -(@low_as_extract 6 _ Logic.eq_refl) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 6)). reflexivity.
Qed.
Lemma mux_value sink guard lhs rhs left_width right_width flag:
 TE.vtyp lhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint left_width ->
 TE.vtyp rhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint right_width ->
 Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::flag] ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)))MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements ->
 TE.vtyp sink(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(maxn left_width right_width) /\
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint(maxn left_width right_width))
 (if flag then zext(Nat.max left_width right_width-left_width)(Store.acc lhs(ActualRegisterLane.ActualRegisterLane.lane_store view))
 else zext(Nat.max left_width right_width-right_width)(Store.acc rhs(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>LT RT Guard Member.
 have[Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.pending _ Member))Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite LT RT in Typ,Value. rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard in Value.
 destruct flag;exact(conj Typ Value).
Qed.
Theorem compute_driver:
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 Store.acc 44496%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(zext 1(LoCircuit.LoCircuit.fit(Fuint 6)(Store.acc 44539%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 move=>State.
 have[G1[G2[G3 Rest]]]:=MDUDividerStateGuards.MDUDividerStateGuards.actual_guards view 3 Logic.eq_refl State.
 have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view 3 Logic.eq_refl State.
 change(Store.acc 44527%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in G1.
 change(Store.acc 44532%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in G2.
 change(Store.acc 44538%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in G3.
 change(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in New.
 have Held:=field_type 44497%num(Fuint 6)ltac:(cbn[fields List.In];tauto).
 have Inc:=node_type _ _ node_check6 44539%num ltac:(cbn[List.In];tauto).
 have Skip:=node_type _ _ node_check7 44530%num ltac:(cbn[List.In];tauto).
 have[T1 V1]:=mux_value 44531%num 44538%num 44539%num 44497%num 6 6 true Inc Held G3 ltac:(cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto).
 have[T2 V2]:=mux_value 44529%num 44532%num 44497%num 44531%num 6 6 false Held T1 G2 ltac:(cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto).
 have[T3 V3]:=mux_value 44524%num 44527%num 44530%num 44529%num 7 6 false Skip T2 G1 ltac:(cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto).
 have[T4 V4]:=mux_value 44496%num 44523%num 44497%num 44524%num 6 7 false Held T3 New ltac:(cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto).
 change(Store.acc 44531%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(zext 0(Store.acc 44539%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in V1.
 change(Store.acc 44529%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(zext 0(Store.acc 44531%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in V2.
 change(Store.acc 44524%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(zext 1(Store.acc 44529%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 change(Store.acc 44496%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(zext 0(Store.acc 44524%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in V4.
 by rewrite V4 V3 V2 V1 !zext0 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem zero_divisor_driver:
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 44496%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 7.
Proof.
 move=>State Divisor.
 have[G1[G2[G3 Rest]]]:=MDUDividerStateGuards.MDUDividerStateGuards.actual_guards view 1 Logic.eq_refl State.
 have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view 1 Logic.eq_refl State.
 change(Store.acc 44527%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in G1.
 change(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in New.
 have DivisorType:=field_type 44388%num(Fuint 64)ltac:(cbn[fields List.In];tauto).
 have Held:=field_type 44497%num(Fuint 6)ltac:(cbn[fields List.In];tauto).
 have SkipType:=node_type _ _ node_check7 44551%num ltac:(cbn[List.In];tauto).
 have RestType:=node_type _ _ node_check6 44529%num ltac:(cbn[List.In];tauto).
 have[_ Zero]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44552%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44388%num)(@Econst VarOrder.T(Fuint 64)(zeros 64)))ltac:(apply MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.pending;cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Zero. cbn[LoFirrtl.type_of_fexpr]in Zero.
 rewrite DivisorType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Divisor in Zero.
 change(Store.acc 44552%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Zero.
 have[SkipType0 Skip]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44530%num(@Emux VarOrder.T(@Eref VarOrder.T 44552%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 44551%num))ltac:(apply MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.pending;cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Skip. cbn[LoFirrtl.type_of_fexpr]in Skip.
 rewrite SkipType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Zero in Skip.
 change(Store.acc 44530%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 7)in Skip.
 cbn[LoFirrtl.type_of_fexpr]in SkipType0. rewrite SkipType in SkipType0.
 have[T1 V1]:=mux_value 44524%num 44527%num 44530%num 44529%num 7 6 true SkipType0 RestType G1 ltac:(cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto).
 have[T2 V2]:=mux_value 44496%num 44523%num 44497%num 44524%num 6 7 false Held T1 New ltac:(cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto).
 change(Store.acc 44524%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(zext 0(Store.acc 44530%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in V1.
 change(Store.acc 44496%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(zext 0(Store.acc 44524%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in V2.
 by rewrite V2 V1 Skip !zext0 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_zeros.
Qed.
Definition increment word:=low 6(LoFirrtl.ebinop_op Badd(Fuint 6)(Fuint 1)word[::true]).
Theorem increment_value:
 Store.acc 44539%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=increment(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have CounterType:=field_type 44497%num(Fuint 6)ltac:(cbn[fields List.In];tauto).
 have AddType:=node_type _ _ node_check7 44543%num ltac:(cbn[List.In];tauto).
 have[_ Add]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44543%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 44497%num)(@Econst VarOrder.T(Fuint 1)[::true]))ltac:(apply MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.pending;cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in Add.
 rewrite CounterType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add.
 have[_ Tail]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44539%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 44543%num))ltac:(apply MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.pending;cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_unary in Tail. cbn[LoFirrtl.type_of_fexpr]in Tail.
 rewrite AddType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Tail.
 change(Store.acc 44539%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(low(size(Store.acc 44543%num(ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 44543%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 rewrite Add !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low in Tail.
 have Bound:6<=7 by reflexivity.
 change(Store.acc 44539%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 6(low 6(low 7(LoFirrtl.ebinop_op Badd(Fuint 6)(Fuint 1)(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::true]))))in Tail.
 by rewrite(low_low _ (leqnn 6))(low_low _ Bound)in Tail.
Qed.
Lemma low6_widen word:
 low 6(LoCircuit.LoCircuit.fit(Fuint 7)(zext 1(LoCircuit.LoCircuit.fit(Fuint 6)word)))=low 6 word.
Proof.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Bound:6<=7 by reflexivity.
 rewrite(low_low _ Bound).
 have Width:size(low 6 word)=6 by apply size_low.
 rewrite -{1}Width low_zext. reflexivity.
Qed.
Theorem compute_next:
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 Store.acc 44497%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 44393%num(ActualRegisterLane.ActualRegisterLane.lane_store view))
 then low 6(Store.acc 44539%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) else zeros 6.
Proof.
 move=>State.
 have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view 3 Logic.eq_refl State.
 rewrite(next_from_raw reset Reset)(compute_driver State)Reset low6_widen.
 destruct reset;reflexivity.
Qed.
Theorem compute_increment_next:
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 Store.acc 44497%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 44393%num(ActualRegisterLane.ActualRegisterLane.lane_store view))
 then increment(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) else zeros 6.
Proof.
 move=>State. rewrite(compute_next State)increment_value.
 unfold increment. by rewrite(low_low _ (leqnn 6)).
Qed.
Theorem zero_divisor_next:
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 44497%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 6.
Proof.
 move=>State Divisor.
 have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view 1 Logic.eq_refl State.
 rewrite(next_from_raw reset Reset)(zero_divisor_driver State Divisor)low_zeros.
 destruct reset;reflexivity.
Qed.
End Actual.
Print Assumptions compute_driver.
Print Assumptions zero_divisor_driver.
Print Assumptions compute_next.
Print Assumptions increment_value.
Print Assumptions compute_increment_next.
Print Assumptions zero_divisor_next.
End MDUDividerCounterDriver.
