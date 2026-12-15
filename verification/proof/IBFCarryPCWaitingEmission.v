From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFCarryPCStep IBFHalfwordPCContract ReferenceBitwiseImmediateI.
Module IBFCarryPCWaitingEmission.






Definition fields:seq VarOrder.T:=[::51431%num;51429%num;51428%num;51427%num;51426%num].
Definition checked_fields:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun id=>TE.find id table==Some(Fuint 39))fields|None=>false end.
Lemma canonical_fields:checked_fields=true. Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id:List.In id fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=canonical_fields. unfold checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id(Fuint 39)Found).
Qed.
Lemma compare_state3 sink tag position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)(from_nat 2 tag))(@Eref VarOrder.T 51294%num)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3 ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::from_nat 2 tag==from_nat 2 3].
Proof.
 move=>Row Valid State.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ sink _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Row Valid)(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State in Value.
 change(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(from_nat 2 tag)(from_nat 2 3)))in Value.
 cbn[LoFirrtl.binop_bcmp]in Value. rewrite !size_from_nat /= !zext0 in Value. exact Value.
Qed.
(* Waiting-state output uses the saved actual carry PC, rather than a fresh
   membership witness or a caller PC equality. The invalid-output branch is
   kept by requiring the real output-mask bit for this selected emission. *)
Theorem waiting3_first_pc:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3 ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State Mask.
 have G0:=compare_state3 51345%num 0(76,101)(erefl _)(erefl true)State.
 have G1:=compare_state3 51363%num 1(76,123)(erefl _)(erefl true)State.
 have G2:=compare_state3 51378%num 2(76,127)(erefl _)(erefl true)State.
 have G3:=compare_state3 51386%num 3(77,0)(erefl _)(erefl true)State.
 have[_ V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51431%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,1)51431%num(@Emux VarOrder.T(@Eref VarOrder.T 51386%num)(@Eref VarOrder.T 51288%num)(@Econst VarOrder.T(Fuint 39)(zeros 39)))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V3. cbn[LoFirrtl.type_of_fexpr]in V3.
 rewrite(NutProof.IBFCarryPCStep.IBFCarryPCStep.old_type view) !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal G3 Nat.max_id maxnn subnn !zext0 in V3.
 have V2:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,2)51429%num 51378%num 51288%num 51431%num 39 39(erefl _)(erefl true)(NutProof.IBFCarryPCStep.IBFCarryPCStep.old_type view)ltac:(apply field_type;cbn[fields List.In];tauto)(erefl _)(erefl _)ltac:(by rewrite G2).
 have InputPC:=FetchQueueFields.FetchQueueFields.field_type view 46566%num(Fuint 39)ltac:(cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
 have OtherPC:TE.vtyp 51430%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
 { have E:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,126)51430%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 51433%num)(@Eref VarOrder.T 51432%num))(erefl _)(erefl true)).
   have AType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,124)51433%num(@Eprim_unop VarOrder.T(Uextr 38 3)(@Eref VarOrder.T 46566%num))(erefl _)(erefl true)).
   have BType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,125)51432%num(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 51292%num))(erefl _)(erefl true)).
   cbn[LoFirrtl.type_of_fexpr]in E,AType,BType. by rewrite AType BType in E. }
 have V1:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,3)51428%num 51363%num 51430%num 51429%num 39 39(erefl _)(erefl true)OtherPC ltac:(apply field_type;cbn[fields List.In];tauto)(erefl _)(erefl _)ltac:(by rewrite G1).
 have V0:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,4)51427%num 51345%num 46566%num 51428%num 39 39(erefl _)(erefl true)InputPC ltac:(apply field_type;cbn[fields List.In];tauto)(erefl _)(erefl _)ltac:(by rewrite G0).
 have MT:=DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51334%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100)51334%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46488%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite MT Mask in Guard.
 change(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Guard.
 have[SinkType[word[Value Sink]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,5)51426%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51427%num))(erefl _)(erefl true).
 have Cond:LoFormalExpr.LoFormalExpr.formal_value_at choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51426%num)[::0](@Eref VarOrder.T 51334%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some[::true] by rewrite /= Guard.
 have Defined:=LoFormalExpr.LoFormalExpr.true_validif_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51426%num)[::](@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51427%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)[::true](Store.acc 51427%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))Cond Logic.eq_refl Logic.eq_refl.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51426%num)(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51427%num))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some(Store.acc 51427%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Defined.
 rewrite Defined in Value. have Word:=Some_inj Value.
 cbn[LoFirrtl.type_of_fexpr]in Sink. rewrite(field_type 51427%num ltac:(cbn[fields List.In];tauto))in Sink. rewrite -Word in Sink.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(77,6)51299%num 51426%num 39(erefl _)(erefl true)ltac:(apply field_type;cbn[fields List.In];tauto))Sink V0 V1 V2 V3 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
End Actual.
Theorem normal_to_waiting3 choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 2 0 ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 3 ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] ->
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(if is_zero(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)else
 if is_zero(Store.acc 51419%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))&&is_zero(Store.acc 51424%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)else Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=>Normal Waiting Mask.
 rewrite(waiting3_first_pc after Waiting Mask)(NutProof.IBFCarryPCStep.IBFCarryPCStep.normal_carry_two_views before after Normal).
 exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 39 _).
Qed.
Print Assumptions waiting3_first_pc.
Print Assumptions normal_to_waiting3.
End IBFCarryPCWaitingEmission.
