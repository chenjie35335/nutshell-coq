From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CSRReturnAddressControl IMNonBRUIssueFunction EXFunctionHistoryRaw FrontendIMOwnerExecution IMBRUNoRedirectControl MscratchWriteOwnerSignal MscratchWriteOwnerZero MstatusBitProjection.
Module IMNonBRUEXRedirectClear.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module AP:=ALUPredictionAgreement.ALUPredictionAgreement.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Lemma bit4 word:extract 4 4 word=[::nth false word 4].
Proof.
 apply(@eq_from_nth _ false);first by rewrite size_extract.
 move=>index. rewrite size_extract. case:index=>[|index]Bound;last discriminate Bound.
 rewrite /extract /high size_low.
 change(nth false(drop 4(low 5 word))0=nth false word 4).
 rewrite nth_drop. exact(MstatusBitProjection.MstatusBitProjection.nth_low_inside 5 word 4 Logic.eq_refl).
Qed.
Theorem actual_function choices k states tokens stores
 (History:H.origin_history choices k states tokens stores)
 {phase previous inputs}(view:V.edge_view choices phase previous inputs states)owner issue:
 C.state_at[::]states=Some(V.view_state view) ->
 T.ex_token tokens=Some owner ->stores owner=Some issue ->
 FrontendIMOwnerExecution.FrontendIMOwnerExecution.recorded_im stores ->
 E.is_bru(Store.acc 8378%num issue)=false ->
 Store.acc 45637%num(A.lane_store view)=[::false] /\ Store.acc 45566%num(A.lane_store view)=[::false].
Proof.
 move=>Root Slot At Recorded NonBRU.
 have[origins[Origins Events]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources _ _ _ _ _ History.
 have Bit:=IMNonBRUIssueFunction.IMNonBRUIssueFunction.actual_issue choices owner issue(Events owner issue At)(Recorded owner issue At)NonBRU.
 have Function:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence _ _ _ _ _ History _ Root owner Slot.
 rewrite At /H.field_value in Function.
 have[_ Bru]:=P.node_legacy _ _ _ _ _ _ _(M.equation view(133,42)45637%num(@Eprim_unop VarOrder.T(Uextr 4 4)(@Eref VarOrder.T 41617%num))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 change(Store.acc 45637%num(A.lane_store view)=C.fit(Fuint 1)(extract 4 4(Store.acc 41617%num(A.lane_store view))))in Bru.
 have BruZero:Store.acc 45637%num(A.lane_store view)=[::false]by rewrite Bru bit4 Function Bit.
 have First:is_zero(Store.acc 45756%num(A.lane_store view))=true.
 { apply(CSRReturnAddressControl.CSRReturnAddressControl.node_band_right view 45756%num 41621%num 45637%num).
   - apply AP.field_type;cbn[AP.fields List.In];tauto.
   - apply AP.field_type;cbn[AP.fields List.In];tauto.
   - apply ReferenceAddPathTypeMembers.type_source_snode_pending. exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(133,99)Logic.eq_refl).
   - by rewrite BruZero. }
 have[w Wrong]:=AP.bit view 45575%num(@Emux VarOrder.T(@Eref VarOrder.T 45785%num)(@Eref VarOrder.T 45784%num)(@Eref VarOrder.T 45783%num))(133,66)Logic.eq_refl Logic.eq_refl ltac:(apply AP.field_type;cbn[AP.fields List.In];tauto).
 have Last:=AP.band view 45566%num 45756%num 45575%num false w(133,100)Logic.eq_refl Logic.eq_refl ltac:(apply AP.field_type;cbn[AP.fields List.In];tauto)ltac:(apply AP.field_type;cbn[AP.fields List.In];tauto)ltac:(have[b VB]:=AP.bit view 45756%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41621%num)(@Eref VarOrder.T 45637%num))(133,99)Logic.eq_refl Logic.eq_refl ltac:(apply AP.field_type;cbn[AP.fields List.In];tauto);rewrite VB in First;destruct b;[discriminate First|exact VB])Wrong.
 exact(conj BruZero Last).
Qed.
End IMNonBRUEXRedirectClear.
