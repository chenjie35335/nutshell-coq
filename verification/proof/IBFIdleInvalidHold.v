From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFExtraTwoInverseControl IBFIdleOddStateStep DUTIBFInvalidInput DUTIBFControlFields DUTIBFIdleSelection DUTIBFStateBindings IBFExtraOffsetRegisterStep UIntForwardingFacts ReferenceImmediateMuxSemantics.
Module IBFIdleInvalidHold.








Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma input_disabled sink left position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T left)(@Eref VarOrder.T 46570%num)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Row Valid LT Input.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Row Valid)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT(DUTIBFControlFields.DUTIBFControlFields.field_type view 46570%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Input in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 rewrite Value UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB andbF. reflexivity.
Qed.
Theorem actual_control:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51293%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0.
Proof.
 move=>State Input.
 have Output:=DUTIBFInvalidInput.DUTIBFInvalidInput.no_output view Input.
 have NoFire:(lsb(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=false by rewrite Output.
 have[NextOff[_[Finish _]]]:=IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.disabled_updates view NoFire.
 have Special:=input_disabled 51424%num 51400%num(76,120)Logic.eq_refl Logic.eq_refl(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.actual_type view 51400%num(Fuint 1)ltac:(cbn[IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.fields List.In];tauto))Input.
 have Jump:=input_disabled 51419%num 51396%num(77,10)Logic.eq_refl Logic.eq_refl(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.actual_type view 51396%num(Fuint 1)ltac:(cbn[IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.fields List.In];tauto))Input.
 have[_ Idle]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,101)51345%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::false;false])(@Eref VarOrder.T 51294%num))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Idle. cbn[LoFirrtl.type_of_fexpr]in Idle.
 rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State in Idle.
 change(Store.acc 51345%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Idle.
 rewrite(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51293 view)(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51339 view)Idle.
 change(LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 51334%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then[::false;false]else LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 51355%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=from_nat 2 0).
 rewrite(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51355 view)Jump(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51423 view)Special(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51434 view)NextOff(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51437 view)Finish State.
 case:(is_zero(Store.acc 51334%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem actual_next:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51294%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0.
Proof. move=>State Input. exact(IBFIdleOddStateStep.IBFIdleOddStateStep.next_idle_from_control view(actual_control State Input)). Qed.
End Actual.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 2 0 ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 0.
Proof.
 move=>State Input.
 rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame).
 exact(actual_next before State Input).
Qed.
Print Assumptions actual_two_views.
End IBFIdleInvalidHold.
