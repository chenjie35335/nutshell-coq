From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFWaitingPredictionValues IBFWaitingPredictionTypes IBFExtraWaitingPCSources IBFCarryPCStep IBFBranchIndexSequentialTypes IBFIMPredictionBitExact IBFCapturedIMWord PC39ArithmeticViews ReferenceImmediateMuxSemantics FetchSequentialPCStep.
Module IBFWaiting2SequentialPrediction.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module B:=IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.
Module W:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Ltac typ:=apply B.field_type;cbn[B.targets List.In];tauto.
Ltac pending:=apply IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_pending;cbn[IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes List.In];tauto.
Lemma saved_successor:
 Store.acc 51384%num(A.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 51288%num(A.lane_store view))(from_nat 3 4)).
Proof.
 have[TA Add]:=P.node_legacy choices phase[::] _ _ 51389%num _
 (M.equation view(77,48)51389%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 51288%num)(@Econst VarOrder.T(Fuint 3)(from_nat 3 4)))(erefl _)(erefl true))(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in TA. rewrite(IBFCarryPCStep.IBFCarryPCStep.old_type view)in TA.
 change(TE.vtyp 51389%num(V.view_types view)=Fuint 40)in TA.
 rewrite value_binary P.value_ref P.value_literal in Add. cbn[LoFirrtl.type_of_fexpr]in Add.
 rewrite(IBFCarryPCStep.IBFCarryPCStep.old_type view)in Add.
 have[_ Tail]:=P.node_legacy choices phase[::] _ _ 51384%num _
 (M.equation view(77,49)51384%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51389%num))(erefl _)(erefl true))(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc 51389%num(A.lane_store view))= 40 by rewrite Add P.fit_uint_low size_low.
 change(Store.acc 51384%num(A.lane_store view)=C.fit(Fuint 39)(low(size(Store.acc 51389%num(A.lane_store view))-1)(Store.acc 51389%num(A.lane_store view))))in Tail.
 by rewrite Tail Size Add !P.fit_uint_low !(low_low _(leqnn 39))(low_low _(erefl true:39<=40)).
Qed.
Theorem actual_sequential:
 Store.acc 51294%num(A.lane_store view)=from_nat 2 2 ->Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51298%num(A.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(A.lane_store view))(from_nat 3 4)).
Proof.
 move=>State Mask.
 have G0:=W.compare_state view 51345%num 0 2(76,101)(erefl _)(erefl true)State.
 have G1:=W.compare_state view 51363%num 1 2(76,123)(erefl _)(erefl true)State.
 have G2:=W.compare_state view 51378%num 2 2(76,127)(erefl _)(erefl true)State.
 have V2:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51371%num 51378%num 51384%num 51383%num ltac:(pending)ltac:(typ)ltac:(typ).
 have V1:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51356%num 51363%num 51372%num 51371%num ltac:(pending)ltac:(typ)ltac:(typ).
 have V0:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51340%num 51345%num 51357%num 51356%num ltac:(pending)ltac:(typ)ltac:(typ).
 rewrite(IBFWaitingPredictionValues.IBFWaitingPredictionValues.unmasked_prediction view Mask)V0 G0 V1 G1 V2 G2 saved_successor !P.fit_uint_low ?(low_low _(leqnn 39)).
 rewrite(W.waiting2_pc view State Mask).
 apply PC39ArithmeticViews.PC39ArithmeticViews.low39_add_ext.
 by rewrite P.fit_uint_low(low_low _(leqnn 39)).
Qed.
Theorem actual_im32_prediction:
 Store.acc 51294%num(A.lane_store view)=from_nat 2 2 ->Store.acc 46488%num(A.lane_store view)=[::false] ->
 extract 1 0(Store.acc 51300%num(A.lane_store view))=[::true;true] ->Store.acc 51296%num(A.lane_store view)=[::false].
Proof. move=>State Mask IM. apply(proj2(IBFIMPredictionBitExact.IBFIMPredictionBitExact.actual_sequential_iff view IM)). exact(actual_sequential State Mask). Qed.
Theorem actual_captured_prediction initial whole id:
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id(A.lane_store view) ->
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id(A.lane_store view) ->
 Store.acc 51294%num(A.lane_store view)=from_nat 2 2 ->Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51296%num(A.lane_store view)=[::false].
Proof.
 move=>Domain Reach Capture State Mask.
 exact(actual_im32_prediction State Mask(IBFCapturedIMWord.IBFCapturedIMWord.captured_word choices initial whole id(A.lane_store view)Domain Reach Capture)).
Qed.
End Actual.
Print Assumptions actual_captured_prediction.
End IBFWaiting2SequentialPrediction.
