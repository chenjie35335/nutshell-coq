From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFNormalFinishControl IBFWaitingPredictionValues IBFWaitingPredictionTypes IBFBranchIndexSequentialTypes IBFExtraWaitingPCSources FetchSequentialPCStep ActualSelectedNodeEquations TypeFlowCertificates ReferenceImmediateMuxSemantics ParameterizedRFTransitionCone.
Module IBFFinishPrediction.








Definition targets:seq VarOrder.T:=[::51443%num;51412%num].
Lemma certificate:TypeFlowCertificates.check_type_targets targets(Fuint 39)(TypeFlowCertificates.propagate_node_types IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes(TypeFlowCertificates.frontier_type_table IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma data_type id:List.In id targets ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
Proof.
 move=>Member. apply(TypeFlowCertificates.checked_type_targets_sound IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes targets(Fuint 39)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=>[key typ]InFront. exact(IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier_type view key typ InFront).
 - apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
   exact(ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_tags IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_pending).
 - exact certificate.
 - exact Member.
Qed.
Ltac typ:=apply IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.field_type;cbn[IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.targets List.In];tauto.
Ltac pending:=apply IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_pending;cbn[IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes List.In];tauto.
Theorem actual_finish extra:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51410%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State Finish Mask.
 have G0:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51345%num 0(if extra then 1 else 0)(76,101)Logic.eq_refl Logic.eq_refl State.
 have G1:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51363%num 1(if extra then 1 else 0)(76,123)Logic.eq_refl Logic.eq_refl State.
 have LeftType:=IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier_type view 46564%num(Fuint 39)ltac:(cbn[IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier List.In];tauto).
 have Idle:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(76,109)51357%num 51410%num 46564%num 51443%num 39 Logic.eq_refl Logic.eq_refl LeftType ltac:(apply data_type;cbn[targets List.In];tauto)ltac:(by rewrite Finish).
 have Extra:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(77,24)51372%num 51410%num 46564%num 51412%num 39 Logic.eq_refl Logic.eq_refl LeftType ltac:(apply data_type;cbn[targets List.In];tauto)ltac:(by rewrite Finish).
 have V1:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51356%num 51363%num 51372%num 51371%num ltac:(pending)ltac:(typ)ltac:(typ).
 have V0:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51340%num 51345%num 51357%num 51356%num ltac:(pending)ltac:(typ)ltac:(typ).
 destruct extra.
 - have Z0:is_zero(Store.acc 51345%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite G0.
   have Z1:is_zero(Store.acc 51363%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite G1.
   by rewrite(IBFWaitingPredictionValues.IBFWaitingPredictionValues.unmasked_prediction view Mask)V0 Z0 V1 Z1 Extra !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - have Z0:is_zero(Store.acc 51345%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite G0.
   by rewrite(IBFWaitingPredictionValues.IBFWaitingPredictionValues.unmasked_prediction view Mask)V0 Z0 Idle !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem actual_normal extra upper:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3(if upper then 4 else 0) ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 (lsb(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State Offset Ordinary Fire Mask.
 have[b0[b1[b2[b3[iv Front]]]]]:=IBFNormalFinishControl.IBFNormalFinishControl.actual_frontier view extra upper State Offset Ordinary Fire Mask.
 have[_ Finish]:=IBFNormalFinishControl.IBFNormalFinishControl.actual_fact view IBFNormalFinishControl.IBFNormalFinishControl.CanSequential extra upper b0 b1 b2 b3 iv Front.
 exact(actual_finish extra State Finish Mask).
Qed.
End Actual.
Print Assumptions actual_normal.
End IBFFinishPrediction.
