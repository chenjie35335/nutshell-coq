From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTIMCNonBRUFunctionActual IMCCompressedWordView EXControlInputOrigin DUTQueueNoSecondCapture EXFunctionJointHistory CSRReturnAddressControl IMNonBRUIssueFunction EXFunctionHistoryRaw FrontendIMOwnerExecution IMBRUNoRedirectControl MscratchWriteOwnerSignal MscratchWriteOwnerZero MstatusBitProjection.
Module IMCNonBRUEXRedirectClear.










Lemma bit4 word:extract 4 4 word=[::nth false word 4].
Proof.
 apply(@eq_from_nth _ false);first by rewrite size_extract.
 move=>index. rewrite size_extract. case:index=>[|index]Bound;last discriminate Bound.
 rewrite /extract /high size_low.
 change(nth false(drop 4(low 5 word))0=nth false word 4).
 rewrite nth_drop. exact(MstatusBitProjection.MstatusBitProjection.nth_low_inside 5 word 4 Logic.eq_refl).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_function choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue:
 LoCircuit.LoCircuit.state_at[::]states=Some(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word(Store.acc 8378%num issue) ->
 low 2(Store.acc 8378%num issue)!=ones 2 ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 8378%num issue)=false ->
 Store.acc 45637%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\ Store.acc 45566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Root Slot At Legal Encoding NonBRU.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[EX _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ Root.
 have WordIssue:=EX owner Slot. rewrite(Projection owner)At in WordIssue. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in WordIssue.
 have[id[second[source[Earlier[Capture[Word[Raw[Observed Rest]]]]]]]]:=EXControlInputOrigin.EXControlInputOrigin.actual_ex_input_origin choices k states tokens stores History _ Root owner Slot.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 have Same:low 32(Store.acc 8378%num issue)=low 32(Store.acc 3388%num source).
 { have Equal:=f_equal(low 32)(eq_trans(esym WordIssue)Word).
   by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _(Logic.eq_refl true:32<=64))in Equal. }
 have SourceLegal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word(Store.acc 3388%num source).
 { apply(proj1(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word_low32 _)).
   rewrite -Same. exact(proj2(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word_low32 _)Legal). }
 have SourceEncoding:low 2(Store.acc 3388%num source)!=ones 2.
 { have Low:=f_equal(low 2)Same. rewrite !(low_low _(Logic.eq_refl true:2<=32))in Low. by rewrite -Low. }
 have SourceNon:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 3388%num source)=false by rewrite -DUTIMCNonBRUFunctionActual.DUTIMCNonBRUFunctionActual.is_bru_low32 -Same DUTIMCNonBRUFunctionActual.DUTIMCNonBRUFunctionActual.is_bru_low32.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have Bit:=DUTIMCNonBRUFunctionActual.DUTIMCNonBRUFunctionActual.actual_legal_input capture ltac:(by rewrite -SameSource) ltac:(by rewrite -SameSource) ltac:(by rewrite -SameSource).
 have Function:=DUTIssueControlContract.DUTIssueControlContract.observed_func view.
 rewrite Raw SameSource in Function.
 have[_ Bru]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,42)45637%num(@Eprim_unop VarOrder.T(Uextr 4 4)(@Eref VarOrder.T 41617%num))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 change(Store.acc 45637%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 4 4(Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Bru.
 have BruZero:Store.acc 45637%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite Bru bit4 Function ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Bit.
 have First:is_zero(Store.acc 45756%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(CSRReturnAddressControl.CSRReturnAddressControl.node_band_right view 45756%num 41621%num 45637%num).
   - apply ALUPredictionAgreement.ALUPredictionAgreement.field_type;cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto.
   - apply ALUPredictionAgreement.ALUPredictionAgreement.field_type;cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto.
   - apply ReferenceAddPathTypeMembers.type_source_snode_pending. exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(133,99)Logic.eq_refl).
   - by rewrite BruZero. }
 have[w Wrong]:=ALUPredictionAgreement.ALUPredictionAgreement.bit view 45575%num(@Emux VarOrder.T(@Eref VarOrder.T 45785%num)(@Eref VarOrder.T 45784%num)(@Eref VarOrder.T 45783%num))(133,66)Logic.eq_refl Logic.eq_refl ltac:(apply ALUPredictionAgreement.ALUPredictionAgreement.field_type;cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto).
 have Last:=ALUPredictionAgreement.ALUPredictionAgreement.band view 45566%num 45756%num 45575%num false w(133,100)Logic.eq_refl Logic.eq_refl ltac:(apply ALUPredictionAgreement.ALUPredictionAgreement.field_type;cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto)ltac:(apply ALUPredictionAgreement.ALUPredictionAgreement.field_type;cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto)ltac:(have[b VB]:=ALUPredictionAgreement.ALUPredictionAgreement.bit view 45756%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41621%num)(@Eref VarOrder.T 45637%num))(133,99)Logic.eq_refl Logic.eq_refl ltac:(apply ALUPredictionAgreement.ALUPredictionAgreement.field_type;cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto);rewrite VB in First;destruct b;[discriminate First|exact VB])Wrong.
 exact(conj BruZero Last).
Qed.
Theorem actual_ordinary_function choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue:
 LoCircuit.LoCircuit.state_at[::]states=Some(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 8378%num issue) ->
 IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(Store.acc 8378%num issue)=false ->
 Store.acc 45637%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\ Store.acc 45566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Root Slot At Recorded NonBRU.
 have[origins[Origins Events]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources _ _ _ _ _ History.
 have Bit:=IMNonBRUIssueFunction.IMNonBRUIssueFunction.actual_issue choices owner issue(Events owner issue At)Recorded NonBRU.
 have Function:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence _ _ _ _ _ History _ Root owner Slot.
 rewrite At /EXFunctionHistory.EXFunctionHistory.field_value in Function.
 have[_ Bru]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,42)45637%num(@Eprim_unop VarOrder.T(Uextr 4 4)(@Eref VarOrder.T 41617%num))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 change(Store.acc 45637%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 4 4(Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Bru.
 have BruZero:Store.acc 45637%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite Bru bit4 Function Bit.
 have First:is_zero(Store.acc 45756%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(CSRReturnAddressControl.CSRReturnAddressControl.node_band_right view 45756%num 41621%num 45637%num).
   - apply ALUPredictionAgreement.ALUPredictionAgreement.field_type;cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto.
   - apply ALUPredictionAgreement.ALUPredictionAgreement.field_type;cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto.
   - apply ReferenceAddPathTypeMembers.type_source_snode_pending. exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(133,99)Logic.eq_refl).
   - by rewrite BruZero. }
 have[w Wrong]:=ALUPredictionAgreement.ALUPredictionAgreement.bit view 45575%num(@Emux VarOrder.T(@Eref VarOrder.T 45785%num)(@Eref VarOrder.T 45784%num)(@Eref VarOrder.T 45783%num))(133,66)Logic.eq_refl Logic.eq_refl ltac:(apply ALUPredictionAgreement.ALUPredictionAgreement.field_type;cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto).
 have Last:=ALUPredictionAgreement.ALUPredictionAgreement.band view 45566%num 45756%num 45575%num false w(133,100)Logic.eq_refl Logic.eq_refl ltac:(apply ALUPredictionAgreement.ALUPredictionAgreement.field_type;cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto)ltac:(apply ALUPredictionAgreement.ALUPredictionAgreement.field_type;cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto)ltac:(have[b VB]:=ALUPredictionAgreement.ALUPredictionAgreement.bit view 45756%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41621%num)(@Eref VarOrder.T 45637%num))(133,99)Logic.eq_refl Logic.eq_refl ltac:(apply ALUPredictionAgreement.ALUPredictionAgreement.field_type;cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto);rewrite VB in First;destruct b;[discriminate First|exact VB])Wrong.
 exact(conj BruZero Last).
Qed.
End IMCNonBRUEXRedirectClear.
