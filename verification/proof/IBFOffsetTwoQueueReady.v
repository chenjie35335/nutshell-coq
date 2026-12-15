From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ReferenceAddPathTypeMembers ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require ReferenceImmediateMuxSemantics.
From NutProof Require IBFOffsetTwoCanIn IBFQueueReadyRoute ParameterizedRFTransitionCone LoExpressionFacts.
From NutProof Require Import LoExpressionFacts.
Module IBFOffsetTwoQueueReady.






Definition nodes : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (51315%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46570%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (51317%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46490%num)) (@Eref VarOrder.T (46226%num))));(@Snode VarOrder.T (51316%num) (@Eref VarOrder.T (51318%num)));(@Snode VarOrder.T (51314%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (51317%num)) (@Eref VarOrder.T (51316%num))));(@Snode VarOrder.T (51313%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (51315%num)) (@Eref VarOrder.T (51314%num))));(@Snode VarOrder.T (51302%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (51313%num)) (@Eref VarOrder.T (51312%num))))].
Definition positions : seq nat := [::9961;9962;9963;9964;9965;9966].
Definition source_at position := reference_type_position_statement (Nat.div position 128,Nat.modulo position 128).
Lemma rows : nodes=map source_at positions. Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position (Nat.div position 128,Nat.modulo position 128)) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma are_nodes : all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true. Proof. reflexivity. Qed.
Definition frontier(extra b0 b2 b3 p0 p1 p2 valid ready:bool):=
 (51318%num,(Fuint 1,[::NutProof.IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.predicts_four p0 p1 p2]))::
 (51312%num,(Fuint 1,[::false]))::NutProof.IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.frontier extra b0 b2 b3 p0 p1 p2 valid ready.
Definition expected(p0 p1 p2 valid ready:bool):=ready&&valid&&NutProof.IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.predicts_four p0 p1 p2.
Lemma certificate extra b0 b2 b3 p0 p1 p2 valid ready:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51302%num(Fuint 1)[::expected p0 p1 p2 valid ready](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier extra b0 b2 b3 p0 p1 p2 valid ready)nodes)=true.
Proof. destruct extra,b0,b2,b3,p0,p1,p2,valid,ready;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Lemma equations {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. apply List.Forall_forall. move=> st Member. have Node:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ are_nodes Member.
 rewrite rows in Member. apply List.in_map_iff in Member as[p[Same Member]].
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 destruct st;try discriminate. apply(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (Nat.div p 128,Nat.modulo p 128) _ _ Same Valid). Qed.
Theorem actual_ready{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)extra b0 b2 b3 p0 p1 p2 valid ready:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.frontier extra b0 b2 b3 p0 p1 p2 valid ready) ->
 Store.acc 46318%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::expected p0 p1 p2 valid ready].
Proof.
 move=>Front. have[[CanType CanValue][LoadType LoadValue]]:=NutProof.IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.actual_can_in view extra b0 b2 b3 p0 p1 p2 valid ready Front.
 have[MaskType Mask]:=(proj1(List.Forall_forall _ _)Front)(46488%num,(Fuint 1,[::false]))ltac:(cbn[NutProof.IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.frontier List.In];tauto).
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51334%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100)51334%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46488%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite MaskType Mask in Guard.
 change(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Guard.
 have[SinkType[word[Value Sink]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,83)51318%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num))(erefl _)(erefl true).
 have Cond:firrtl.LoFormalExpr.LoFormalExpr.formal_value_at choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.NodeBody 51318%num)[::0](@Eref VarOrder.T 51334%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some[::true] by rewrite /= Guard.
 have Defined:=firrtl.LoFormalExpr.LoFormalExpr.true_validif_value choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.NodeBody 51318%num)[::](@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)[::true](Store.acc 51341%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))Cond Logic.eq_refl Logic.eq_refl.
 change(firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.NodeBody 51318%num)(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some(Store.acc 51341%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Defined.
 rewrite Defined in Value. have Word:=Some_inj Value.
 cbn[LoFirrtl.type_of_fexpr]in SinkType,Sink. rewrite CanType in SinkType,Sink.
 rewrite -Word CanValue in Sink.
 change(Store.acc 51318%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::NutProof.IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.predicts_four p0 p1 p2])in Sink.
 have Expanded:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier extra b0 b2 b3 p0 p1 p2 valid ready).
 { constructor;first exact(conj SinkType Sink). constructor;first exact(conj LoadType LoadValue). exact Front. }
 have[_ Ready]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound(frontier extra b0 b2 b3 p0 p1 p2 valid ready)nodes 51302%num(Fuint 1)[::expected p0 p1 p2 valid ready]choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Expanded(equations view)(certificate extra b0 b2 b3 p0 p1 p2 valid ready).
 rewrite(IBFQueueReadyRoute.IBFQueueReadyRoute.actual_route view)Ready. case:(expected p0 p1 p2 valid ready);reflexivity.
Qed.
Theorem actual_no_ready{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)extra b0 b2 b3 p0 p1 p2 valid ready:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.frontier extra b0 b2 b3 p0 p1 p2 valid ready) ->
 NutProof.IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.predicts_four p0 p1 p2=false ->Store.acc 46318%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Front NotFour. by rewrite(actual_ready view extra b0 b2 b3 p0 p1 p2 valid ready Front)/expected NotFour andbF.
Qed.
Print Assumptions actual_no_ready.
End IBFOffsetTwoQueueReady.
