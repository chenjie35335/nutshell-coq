From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require IBFNormalFinishControl IBFOffsetTwoCanIn IBFOffsetTwoQueueReady IBFQueueReadyRoute EffectiveWriteIntent ReferenceImmediateMuxSemantics ParameterizedRFTransitionCone DUTIBFControlFields.
Module IBFNormalFinishStep.










Definition type_fields:seq(VarOrder.T*fgtyp):=[::(51324%num,Fuint 1);(46570%num,Fuint 1)].
Definition type_targets:seq VarOrder.T:=[::51417%num;51373%num;51358%num;51341%num;51312%num].
Lemma type_certificate:
 check_type_targets type_targets(Fuint 1)(propagate_node_types NutProof.IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.nodes(frontier_type_table type_fields))=true.
Proof. vm_compute. reflexivity. Qed.
Definition ready_front(iv load:bool):=[::(51318%num,(Fuint 1,[::true]));(51312%num,(Fuint 1,[::load]));(46570%num,(Fuint 1,[::iv]));(46226%num,(Fuint 1,[::true]));(46490%num,(Fuint 1,[::true]))].
Lemma ready_certificate iv load:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51302%num(Fuint 1)[::true]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(ready_front iv load)NutProof.IBFOffsetTwoQueueReady.IBFOffsetTwoQueueReady.nodes)=true.
Proof. destruct iv,load;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_type id:List.In id type_targets ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. apply(checked_type_targets_sound type_fields NutProof.IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.nodes type_targets(Fuint 1)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - have[OrdinaryType _]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))Logic.eq_refl Logic.eq_refl.
   change(TE.vtyp 51324%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in OrdinaryType.
   constructor;first exact OrdinaryType.
   constructor;first exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46570%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)). constructor.
 - apply(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). exact(NutProof.IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.equations view).
 - exact type_certificate.
 - exact Member.
Qed.
Ltac typed:=apply actual_type;cbn[type_targets List.In];tauto.
Lemma bor_left_true sink left right position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp left(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->TE.vtyp right(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 TE.vtyp sink(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Row Valid LT RT Left.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Row Valid)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite LT RT in Typ.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT Left in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 change(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(orB[::true](Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 split;first exact Typ. rewrite Value NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 destruct(Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit rest];first reflexivity.
 by rewrite orB_cons low_cons low0 orTb.
Qed.
Lemma normal_can extra upper b0 b1 b2 b3 iv:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.IBFNormalFinishControl.IBFNormalFinishControl.frontier extra upper b0 b1 b2 b3 iv) ->
 TE.vtyp 51341%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 51341%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Front.
 have[SeqType Seq]:=NutProof.IBFNormalFinishControl.IBFNormalFinishControl.actual_fact view NutProof.IBFNormalFinishControl.IBFNormalFinishControl.CanSequential extra upper b0 b1 b2 b3 iv Front.
 have[_ Idle]:=NutProof.IBFNormalFinishControl.IBFNormalFinishControl.actual_fact view NutProof.IBFNormalFinishControl.IBFNormalFinishControl.StateIdle extra upper b0 b1 b2 b3 iv Front.
 have[_ Extra]:=NutProof.IBFNormalFinishControl.IBFNormalFinishControl.actual_fact view NutProof.IBFNormalFinishControl.IBFNormalFinishControl.StateExtra extra upper b0 b1 b2 b3 iv Front.
 have[T0 V0]:=bor_left_true 51359%num 51410%num 51417%num(76,103)Logic.eq_refl Logic.eq_refl SeqType ltac:(typed)Seq.
 have[T1 V1]:=bor_left_true 51374%num 51410%num 51417%num(77,18)Logic.eq_refl Logic.eq_refl SeqType ltac:(typed)Seq.
 split;first typed. destruct extra.
 - have Inner:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(77,65)51358%num 51363%num 51374%num 51373%num 1 Logic.eq_refl Logic.eq_refl T1 ltac:(typed)ltac:(by rewrite Extra).
   have Outer:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,74)51341%num 51345%num 51359%num 51358%num 1 1 Logic.eq_refl Logic.eq_refl T0 ltac:(typed)Logic.eq_refl Logic.eq_refl ltac:(by rewrite Idle).
   by rewrite Outer Inner V1.
 - have Outer:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(77,74)51341%num 51345%num 51359%num 51358%num 1 Logic.eq_refl Logic.eq_refl T0 ltac:(typed)ltac:(by rewrite Idle).
   by rewrite Outer V0.
Qed.
Lemma masked_can extra upper b0 b1 b2 b3 iv:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.IBFNormalFinishControl.IBFNormalFinishControl.frontier extra upper b0 b1 b2 b3 iv) ->
 TE.vtyp 51318%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 51318%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Front. have[CanType CanValue]:=normal_can extra upper b0 b1 b2 b3 iv Front.
 have[MaskType Mask]:=(proj1(List.Forall_forall _ _)Front)(46488%num,(Fuint 1,[::false]))ltac:(cbn[NutProof.IBFNormalFinishControl.IBFNormalFinishControl.frontier List.In];tauto).
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51334%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100)51334%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46488%num)(@Econst VarOrder.T(Fuint 1)[::false]))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite MaskType Mask in Guard.
 change(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Guard.
 have[SinkType[word[Value Sink]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,83)51318%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num))Logic.eq_refl Logic.eq_refl.
 have Cond:firrtl.LoFormalExpr.LoFormalExpr.formal_value_at choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.NodeBody 51318%num)[::0](@Eref VarOrder.T 51334%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some[::true] by rewrite /= Guard.
 have Defined:=firrtl.LoFormalExpr.LoFormalExpr.true_validif_value choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.NodeBody 51318%num)[::](@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)[::true](Store.acc 51341%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))Cond Logic.eq_refl Logic.eq_refl.
 change(firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.NodeBody 51318%num)(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some(Store.acc 51341%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Defined.
 rewrite Defined in Value. injection Value as Equal.
 cbn[LoFirrtl.type_of_fexpr]in SinkType,Sink. rewrite CanType in SinkType,Sink.
 split;first exact SinkType. by rewrite Sink -Equal CanValue.
Qed.
Theorem actual_ready extra upper:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3(if upper then 4 else 0) ->
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 46318%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>State Offset Ordinary Fire Mask.
 have[b0[b1[b2[b3[iv Front]]]]]:=NutProof.IBFNormalFinishControl.IBFNormalFinishControl.actual_frontier view extra upper State Offset Ordinary Fire Mask.
 have[CanType CanValue]:=masked_can extra upper b0 b1 b2 b3 iv Front.
 have[LoadType[word[Eval Sink]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,83)51312%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 51461%num)(@Eref VarOrder.T 51460%num))Logic.eq_refl Logic.eq_refl.
 have Width:size(Store.acc 51312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Sink -LoadType (actual_type 51312%num ltac:(cbn[type_targets List.In];tauto))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[load Load]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 have Expanded:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(ready_front iv load).
 { unfold ready_front. constructor;first exact(conj CanType CanValue).
   constructor;first exact(conj(actual_type 51312%num ltac:(cbn[type_targets List.In];tauto))Load).
   constructor;first exact((proj1(List.Forall_forall _ _)Front)(46570%num,(Fuint 1,[::iv]))ltac:(cbn[NutProof.IBFNormalFinishControl.IBFNormalFinishControl.frontier List.In];tauto)).
   constructor;first exact((proj1(List.Forall_forall _ _)Front)(46226%num,(Fuint 1,[::true]))ltac:(cbn[NutProof.IBFNormalFinishControl.IBFNormalFinishControl.frontier List.In];tauto)).
   constructor;first exact((proj1(List.Forall_forall _ _)Front)(46490%num,(Fuint 1,[::true]))ltac:(cbn[NutProof.IBFNormalFinishControl.IBFNormalFinishControl.frontier List.In];tauto)).
   constructor. }
 have[_ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound(ready_front iv load)NutProof.IBFOffsetTwoQueueReady.IBFOffsetTwoQueueReady.nodes 51302%num(Fuint 1)[::true]choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Expanded(NutProof.IBFOffsetTwoQueueReady.IBFOffsetTwoQueueReady.equations view)(ready_certificate iv load).
 by rewrite(IBFQueueReadyRoute.IBFQueueReadyRoute.actual_route view)Value.
Qed.
Theorem actual_finish extra upper:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3(if upper then 4 else 0) ->
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46318%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0.
Proof.
 move=>State Offset Ordinary Fire Mask.
 exact(conj(actual_ready extra upper State Offset Ordinary Fire Mask)(NutProof.IBFNormalFinishControl.IBFNormalFinishControl.actual_next_idle view extra upper State Offset Ordinary Fire Mask)).
Qed.
End Actual.
Print Assumptions actual_finish.
End IBFNormalFinishStep.
