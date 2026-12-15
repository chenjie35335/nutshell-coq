From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMCPCJointInvariantDraft FetchResetAliases FetchPCResetStallStep IBFRedirectStateCancellation IMCFCaptureControlFacts IBF101ProtocolBindings DUTIBFStateBindings DUTIBFStateInitialization IMCFetchRequestSourceList IMStrictLinkedCheckerWindow DUTDecoderFIFOIssueStep PipelineResetCoherence.
Module IMCPCResetReleasePhysical.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma raw_reset_hot:
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 rewrite(FetchResetAliases.FetchResetAliases.core_source view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 destruct(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit rest];first discriminate.
 destruct bit;first reflexivity. rewrite low_cons low0. discriminate.
Qed.
Lemma pending_cancel:
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof. move=>Hot. by rewrite/IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(FetchResetAliases.FetchResetAliases.cache_reset_equal view)Hot. Qed.
Lemma ibf_reset_hot:
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Hot. have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46571%num 1343%num 1 ltac:(apply IMCFCaptureControlFacts.IMCFCaptureControlFacts.reset_pending;cbn[IMCFCaptureControlFacts.IMCFCaptureControlFacts.reset_statements List.In];tauto)ltac:(apply IBF101ProtocolBindings.IBF101ProtocolBindings.field_type;cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto).
 have Fitted:LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite(FetchResetAliases.FetchResetAliases.core_source view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 by rewrite Alias(FetchResetAliases.FetchResetAliases.shared_reset view)Fitted.
Qed.
Lemma ibf_next_idle:
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 51294%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0.
Proof.
 move=>Hot. have IR:=ibf_reset_hot Hot.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 unfold DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(IBFRedirectStateCancellation.IBFRedirectStateCancellation.control_type view 51293%num ltac:(cbn[IBFRedirectStateCancellation.IBFRedirectStateCancellation.targets List.In];tauto))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal IR in Value.
 change(Some(from_nat 2 0)=Some word)in Value. injection Value as Same. subst word. exact Next.
Qed.
End Actual.
Theorem actual_physical_pc choices initial whole before after:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2 0 /\
 low 39(Store.acc 51583%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=low 39 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reset_pc.
Proof.
 move=>Link Hot. have[rv[Store State]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ Link.
 split.
 - rewrite -Store(ActualRegisterLane.ActualRegisterLane.lane_current_carry rv 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame).
   exact(ibf_next_idle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Hot).
 - rewrite -Store(FetchPCResetStallStep.FetchPCResetStallStep.two_views choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)rv)(FetchResetAliases.FetchResetAliases.pc_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))Hot.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39)). reflexivity.
Qed.
Theorem actual_history_empty choices reset_sample initial whole before after records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 exists cache1 relay1 q1,
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after cache1 relay1 q1 seed None /\IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices after q1=[::].
Proof.
 move=>Init Domain Past Link History Hot.
 have Physical:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.physical _ _ _ _ _ _ _ _ _ History.
 have[Joint _]:=IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.facts _ _ _ _ _ _ _ _ Physical.
 have[head[enq[reset[Bound[Head[Enq[ResetWord Next]]]]]]]:=IMCFetchNonemptyRequestTagsStep.IMCFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Init Domain Past Link Joint.
 have[dequeue Order]:=IMCFetchRequestSourceList.IMCFetchRequestSourceList.actual_step _ _ _ _ _ _ _ _ _ head enq reset Physical Link Bound Head Enq ResetWord.
 have Cancel:=pending_cancel(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Hot.
 rewrite Cancel in Order.
 have NextHistory:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.step choices initial whole before after cache relay q seed pending records head enq reset History Past Link Bound Head Enq ResetWord Next.
 unfold IMCFetchActivePendingStep.IMCFetchActivePendingStep.advance in NextHistory. rewrite Cancel in NextHistory.
 eexists;eexists;eexists. exact(conj NextHistory Order).
Qed.
Theorem actual_frontend_empty choices initial whole before after entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole before entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 exists last1 origins1 sources1 owners1,
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole after None last1 origins1[::]sources1 owners1 /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins choices after None[::]sources1 owners1=[::].
Proof.
 move=>Flow Link Eval Hot.
 have Next:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.step _ _ _ _ _ _ _ _ _ _ _ Flow Link Eval.
 have Entry:DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry=None by rewrite/DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance(FetchResetAliases.FetchResetAliases.shared_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))Hot.
 have Decoder:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.decoder_flow _ _ _ _ _ _ _ _ _ _ Flow.
 have[_ QueueFlow]:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Decoder.
 have[valid[r0[r1[flush[Control NextQueue]]]]]:=DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.link_flow _ _ _ _ _ _ _ QueueFlow Link Eval.
 unfold DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.mutation in NextQueue.
 rewrite(raw_reset_hot(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Hot)/= in NextQueue.
 have[_ Empty]:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ NextQueue.
 rewrite Entry -Empty in Next.
 have Tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=None /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=None.
 { destruct Link. cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in Hot|-*. rewrite/EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens Hot. split;reflexivity. }
 eexists;eexists;eexists;eexists. split;first exact Next.
 by rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins(proj1 Tokens)(proj2 Tokens).
Qed.
End IMCPCResetReleasePhysical.
