From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFOffsetTwoNoFinish IBFWaitingPredictionValues IBFWaitingPredictionTypes IBFHalfwordPCContract PC39ArithmeticViews ActualSelectedNodeEquations TypeFlowCertificates IBFExtraWaitingPCSources IMPCForceBirthSound.
Module IMPCForceSequentialPrediction.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module B:=IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.
Module W:=IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.
Module Half:=IBFHalfwordPCContract.IBFHalfwordPCContract.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module Capture:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Definition targets:seq VarOrder.T:=[::51413%num;51414%num;51412%num].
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
Lemma extra_plus4:
 Store.acc 51413%num(A.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(A.lane_store view))(from_nat 3 4)).
Proof.
 have[TA Add]:=Fit.node_legacy choices phase[::]_ _ 51415%num _
 (M.equation view(77,21)51415%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 51299%num)(@Econst VarOrder.T(Fuint 3)(from_nat 3 4)))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have PCType:=B.field_type view 51299%num(Fuint 39)ltac:(cbn[B.fields List.In];tauto).
 rewrite value_binary Fit.value_ref Fit.value_literal in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add. rewrite PCType in TA,Add.
 have[_ Tail]:=Fit.node_legacy choices phase[::]_ _ 51413%num _
 (M.equation view(77,22)51413%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51415%num))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc 51415%num(A.lane_store view))=40 by rewrite Add Fit.fit_uint_low size_low.
 change(Store.acc 51413%num(A.lane_store view)=C.fit(Fuint 39)(low(size(Store.acc 51415%num(A.lane_store view))-1)(Store.acc 51415%num(A.lane_store view))))in Tail.
 by rewrite Tail Size Add !Fit.fit_uint_low !(low_low _(leqnn 39))(low_low _(erefl true:39<=40)).
Qed.
Theorem actual_offset_two extra:
 Store.acc 51294%num(A.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3 2 ->
 Store.acc 51324%num(A.lane_store view)=[::false] ->
 nth false(Store.acc 46500%num(A.lane_store view))1=false ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51298%num(A.lane_store view)=Debt.plus4(A.lane_store view).
Proof.
 move=>State Offset Ordinary Branch Mask.
 have NoFinish:=IBFOffsetTwoNoFinish.IBFOffsetTwoNoFinish.actual_no_finish view Offset Ordinary Branch.
 have G0:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51345%num 0(if extra then 1 else 0)(76,101)Logic.eq_refl Logic.eq_refl State.
 have G1:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51363%num 1(if extra then 1 else 0)(76,123)Logic.eq_refl Logic.eq_refl State.
 have IdleCandidate:=M.inactive_mux view(76,108)51443%num 51324%num 51445%num 51444%num 39 39 Logic.eq_refl Logic.eq_refl
 (Half.increment_type view 51445%num ltac:(cbn[List.In];tauto))(Half.increment_type view 51444%num ltac:(cbn[List.In];tauto))Logic.eq_refl Logic.eq_refl ltac:(by rewrite Ordinary).
 have ExtraCandidate:=M.inactive_mux view(77,23)51412%num 51324%num 51414%num 51413%num 39 39 Logic.eq_refl Logic.eq_refl
 (data_type 51414%num ltac:(cbn[targets List.In];tauto))(data_type 51413%num ltac:(cbn[targets List.In];tauto))Logic.eq_refl Logic.eq_refl ltac:(by rewrite Ordinary).
 have InputType:=B.frontier_type view 46564%num(Fuint 39)ltac:(cbn[B.frontier List.In];tauto).
 have Idle:=M.inactive_mux view(76,109)51357%num 51410%num 46564%num 51443%num 39 39 Logic.eq_refl Logic.eq_refl InputType (Half.increment_type view 51443%num ltac:(cbn[List.In];tauto))Logic.eq_refl Logic.eq_refl ltac:(by rewrite NoFinish).
 have Extra:=M.inactive_mux view(77,24)51372%num 51410%num 46564%num 51412%num 39 39 Logic.eq_refl Logic.eq_refl InputType(data_type 51412%num ltac:(cbn[targets List.In];tauto))Logic.eq_refl Logic.eq_refl ltac:(by rewrite NoFinish).
 have V1:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51356%num 51363%num 51372%num 51371%num ltac:(pending)ltac:(typ)ltac:(typ).
 have V0:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51340%num 51345%num 51357%num 51356%num ltac:(pending)ltac:(typ)ltac:(typ).
 rewrite(IBFWaitingPredictionValues.IBFWaitingPredictionValues.unmasked_prediction view Mask)V0 G0.
 destruct extra.
 - rewrite V1 G1 Extra ExtraCandidate extra_plus4 !Fit.fit_uint_low !(low_low _(leqnn 39)). reflexivity.
 - rewrite Idle IdleCandidate(Half.advance4 view) !Fit.fit_uint_low !(low_low _(leqnn 39)).
   unfold Debt.plus4. rewrite(Half.normal_first_pc view State Mask).
   apply PC39ArithmeticViews.PC39ArithmeticViews.low39_add_ext. by rewrite low_low.
Qed.
End Actual.
Theorem actual_prediction choices initial whole current records:
 S.execution choices initial whole current records ->D.domain choices initial whole ->
 Capture.capturing(Debt.point_store choices current) ->Debt.force_shape(Debt.point_store choices current) ->
 Store.acc 51298%num(Debt.point_store choices current)=Debt.plus4(Debt.point_store choices current).
Proof.
 move=>Run Domain Fire[State[Offset[Branch Force]]].
 have[_[_[Ordinary[_[Mask _]]]]]:=Capture.actual_capture choices initial whole current records Run Domain Fire.
 destruct State as[Idle|Extra].
 - exact(actual_offset_two(P.actual choices current)false Idle Offset Ordinary Branch Mask).
 - exact(actual_offset_two(P.actual choices current)true Extra Offset Ordinary Branch Mask).
Qed.
Print Assumptions actual_prediction.
End IMPCForceSequentialPrediction.
