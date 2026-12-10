From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMPCJointInvariantDraft FetchResetAliases FetchPCResetStallStep IBFRedirectStateCancellation IMCFCaptureControlFacts IBF101ProtocolBindings DUTIBFStateBindings DUTIBFStateInitialization IMFetchRequestSourceList IMStrictLinkedCheckerWindow DUTDecoderFIFOIssueStep PipelineResetCoherence.
Module IMPCResetReleasePhysical.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module X:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Reset:=FetchResetAliases.FetchResetAliases.
Module B:=DUTIBFStateBindings.DUTIBFStateBindings.
Module I:=IBFRedirectStateCancellation.IBFRedirectStateCancellation.
Module CF:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module Pending:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Tags:=FetchRequestTagHistory.FetchRequestTagHistory.
Module ListSource:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module Queue:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module Front:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Window:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma raw_reset_hot:
 is_zero(Store.acc 1297%num(A.lane_store view))=false ->is_zero(Store.acc 2%num(A.lane_store view))=false.
Proof.
 rewrite(Reset.core_source view)X.fit_uint_low.
 destruct(Store.acc 2%num(A.lane_store view))as[|bit rest];first discriminate.
 destruct bit;first reflexivity. rewrite low_cons low0. discriminate.
Qed.
Lemma pending_cancel:
 is_zero(Store.acc 1297%num(A.lane_store view))=false ->Pending.cancel(A.lane_store view)=true.
Proof. move=>Hot. by rewrite/Pending.cancel(Reset.cache_reset_equal view)Hot. Qed.
Lemma ibf_reset_hot:
 is_zero(Store.acc 1297%num(A.lane_store view))=false ->is_zero(Store.acc 46571%num(A.lane_store view))=false.
Proof.
 move=>Hot. have Alias:=A.lane_reference_connection view 46571%num 1343%num 1 ltac:(apply CF.reset_pending;cbn[CF.reset_statements List.In];tauto)ltac:(apply IBF101ProtocolBindings.IBF101ProtocolBindings.field_type;cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto).
 have Fitted:C.fit(Fuint 1)(Store.acc 1297%num(A.lane_store view))=Store.acc 1297%num(A.lane_store view) by rewrite(Reset.core_source view)X.fit_idempotent.
 by rewrite Alias(Reset.shared_reset view)Fitted.
Qed.
Lemma ibf_next_idle:
 is_zero(Store.acc 1297%num(A.lane_store view))=false ->Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 0.
Proof.
 move=>Hot. have IR:=ibf_reset_hot Hot.
 have[word[Value Next]]:=A.lane_driver_value view 51294%num 2 46572%num B.state_decl_prefix B.state_decl_suffix B.state_drive_prefix B.state_drive_suffix B.state_driver_body B.state_decl_split B.state_drive_split B.state_reg_member B.state_decl_before B.state_decl_after B.state_drive_after.
 rewrite(F.invalid_free_value B.state_driver_body choices phase[::](F.ConnectionBody 51294%num)(A.lane_store view)(V.view_types view)Logic.eq_refl)in Value.
 unfold B.state_driver_body in Value. rewrite X.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(I.control_type view 51293%num ltac:(cbn[I.targets List.In];tauto))!X.value_ref X.value_literal IR in Value.
 change(Some(from_nat 2 0)=Some word)in Value. injection Value as Same. subst word. exact Next.
Qed.
End Actual.
Theorem actual_physical_pc choices initial whole before after:
 P.link Q.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=false ->
 Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2 0 /\
 low 39(Store.acc 51583%num(A.lane_store(P.actual choices after)))=low 39 E.reset_pc.
Proof.
 move=>Link Hot. have[rv[Store State]]:=Window.next_view _ _ _ _ _ Link.
 split.
 - rewrite -Store(A.lane_current_carry rv 51294%num 2 46572%num B.state_decl_prefix B.state_decl_suffix(V.view_state(P.actual choices before))(V.view_root(P.actual choices before))B.state_decl_split B.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame).
   exact(ibf_next_idle(P.actual choices before)Hot).
 - rewrite -Store(FetchPCResetStallStep.FetchPCResetStallStep.two_views choices(F.Cycle(P.cycle choices before))(F.Cycle(P.cycle choices before).+1)(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.inputs choices after)(P.states choices after)(P.actual choices before)rv)(Reset.pc_reset_equal(P.actual choices before))Hot.
   rewrite X.fit_uint_low(low_low _(leqnn 39)). reflexivity.
Qed.
Theorem actual_history_empty choices reset_sample initial whole before after records cache relay q seed pending:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 S.execution choices initial whole before records ->P.link Q.LoadQueue choices initial whole before after ->
 H.history choices initial whole before cache relay q seed pending ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=false ->
 exists cache1 relay1 q1,
 H.history choices initial whole after cache1 relay1 q1 seed None /\ListSource.queued choices after q1=[::].
Proof.
 move=>Init Domain Past Link History Hot.
 have Physical:=H.physical _ _ _ _ _ _ _ _ _ History.
 have[Joint _]:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.facts _ _ _ _ _ _ _ _ Physical.
 have[head[enq[reset[Bound[Head[Enq[ResetWord Next]]]]]]]:=IMFetchNonemptyRequestTagsStep.IMFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Init Domain Past Link Joint.
 have[dequeue Order]:=ListSource.actual_step _ _ _ _ _ _ _ _ _ head enq reset Physical Link Bound Head Enq ResetWord.
 have Cancel:=pending_cancel(P.actual choices before)Hot.
 rewrite Cancel in Order.
 have NextHistory:=H.step choices initial whole before after cache relay q seed pending records head enq reset History Past Link Bound Head Enq ResetWord Next.
 unfold Pending.advance in NextHistory. rewrite Cancel in NextHistory.
 eexists;eexists;eexists. exact(conj NextHistory Order).
Qed.
Theorem actual_frontend_empty choices initial whole before after entry last origins items sources owners:
 G.flow choices initial whole before entry last origins items sources owners ->
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=false ->
 exists last1 origins1 sources1 owners1,
 G.flow choices initial whole after None last1 origins1[::]sources1 owners1 /\J.live_origins choices after None[::]sources1 owners1=[::].
Proof.
 move=>Flow Link Eval Hot.
 have Next:=G.step _ _ _ _ _ _ _ _ _ _ _ Flow Link Eval.
 have Entry:Front.advance(P.cycle choices before)(A.lane_store(P.actual choices before))entry=None by rewrite/Front.advance(Reset.shared_reset(P.actual choices before))Hot.
 have Decoder:=G.decoder_flow _ _ _ _ _ _ _ _ _ _ Flow.
 have[_ QueueFlow]:=L.histories _ _ _ _ _ _ _ _ _ Decoder.
 have[valid[r0[r1[flush[Control NextQueue]]]]]:=DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.link_flow _ _ _ _ _ _ _ QueueFlow Link Eval.
 unfold DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.mutation in NextQueue.
 rewrite(raw_reset_hot(P.actual choices before)Hot)/= in NextQueue.
 have[_ Empty]:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ NextQueue.
 rewrite Entry -Empty in Next.
 have Tokens:T.ex_token(P.tokens choices after)=None /\T.wb_token(P.tokens choices after)=None.
 { destruct Link. cbn[P.point_of P.tokens P.actual]in Hot|-*. rewrite/T.advance_tokens Hot. split;reflexivity. }
 eexists;eexists;eexists;eexists. split;first exact Next.
 by rewrite/J.live_origins/J.slot_origins/J.buffered_origins(proj1 Tokens)(proj2 Tokens).
Qed.
End IMPCResetReleasePhysical.
