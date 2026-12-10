From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFNormalFinishControl IBFWaitingPredictionValues IBFWaitingPredictionTypes IBFBranchIndexSequentialTypes IBFExtraWaitingPCSources FetchSequentialPCStep ActualSelectedNodeEquations TypeFlowCertificates ReferenceImmediateMuxSemantics ParameterizedRFTransitionCone.
Module IBFFinishPrediction.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module B:=IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.
Module W:=IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module N:=IBFNormalFinishControl.IBFNormalFinishControl.
Definition targets:seq VarOrder.T:=[::51443%num;51412%num].
Lemma certificate:TypeFlowCertificates.check_type_targets targets(Fuint 39)(TypeFlowCertificates.propagate_node_types B.nodes(TypeFlowCertificates.frontier_type_table B.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma data_type id:List.In id targets ->TE.vtyp id(V.view_types view)=Fuint 39.
Proof.
 move=>Member. apply(TypeFlowCertificates.checked_type_targets_sound B.frontier B.nodes targets(Fuint 39)(V.view_types view)).
 - apply List.Forall_forall. move=>[key typ]InFront. exact(B.frontier_type view key typ InFront).
 - apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](V.view_types view)(A.lane_store view)).
   exact(ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.nodes B.node_tags B.node_pending).
 - exact certificate.
 - exact Member.
Qed.
Ltac typ:=apply W.field_type;cbn[W.targets List.In];tauto.
Ltac pending:=apply B.node_pending;cbn[B.nodes List.In];tauto.
Theorem actual_finish extra:
 Store.acc 51294%num(A.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51410%num(A.lane_store view)=[::true] ->Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51298%num(A.lane_store view)=C.fit(Fuint 39)(Store.acc 46564%num(A.lane_store view)).
Proof.
 move=>State Finish Mask.
 have G0:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51345%num 0(if extra then 1 else 0)(76,101)Logic.eq_refl Logic.eq_refl State.
 have G1:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51363%num 1(if extra then 1 else 0)(76,123)Logic.eq_refl Logic.eq_refl State.
 have LeftType:=B.frontier_type view 46564%num(Fuint 39)ltac:(cbn[B.frontier List.In];tauto).
 have Idle:=M.active_mux view(76,109)51357%num 51410%num 46564%num 51443%num 39 Logic.eq_refl Logic.eq_refl LeftType ltac:(apply data_type;cbn[targets List.In];tauto)ltac:(by rewrite Finish).
 have Extra:=M.active_mux view(77,24)51372%num 51410%num 46564%num 51412%num 39 Logic.eq_refl Logic.eq_refl LeftType ltac:(apply data_type;cbn[targets List.In];tauto)ltac:(by rewrite Finish).
 have V1:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51356%num 51363%num 51372%num 51371%num ltac:(pending)ltac:(typ)ltac:(typ).
 have V0:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51340%num 51345%num 51357%num 51356%num ltac:(pending)ltac:(typ)ltac:(typ).
 destruct extra.
 - have Z0:is_zero(Store.acc 51345%num(A.lane_store view))=true by rewrite G0.
   have Z1:is_zero(Store.acc 51363%num(A.lane_store view))=false by rewrite G1.
   by rewrite(IBFWaitingPredictionValues.IBFWaitingPredictionValues.unmasked_prediction view Mask)V0 Z0 V1 Z1 Extra !P.fit_idempotent.
 - have Z0:is_zero(Store.acc 51345%num(A.lane_store view))=false by rewrite G0.
   by rewrite(IBFWaitingPredictionValues.IBFWaitingPredictionValues.unmasked_prediction view Mask)V0 Z0 Idle !P.fit_idempotent.
Qed.
Theorem actual_normal extra upper:
 Store.acc 51294%num(A.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3(if upper then 4 else 0) ->
 Store.acc 51324%num(A.lane_store view)=[::false] ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=true ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51298%num(A.lane_store view)=C.fit(Fuint 39)(Store.acc 46564%num(A.lane_store view)).
Proof.
 move=>State Offset Ordinary Fire Mask.
 have[b0[b1[b2[b3[iv Front]]]]]:=N.actual_frontier view extra upper State Offset Ordinary Fire Mask.
 have[_ Finish]:=N.actual_fact view N.CanSequential extra upper b0 b1 b2 b3 iv Front.
 exact(actual_finish extra State Finish Mask).
Qed.
End Actual.
Print Assumptions actual_normal.
End IBFFinishPrediction.
