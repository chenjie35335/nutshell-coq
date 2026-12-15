From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTDecoderFIFOIssueStep FrontendCFConsumeOrder FetchRedirectCancellation DUTFrontendPipelineFields ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves ReferenceRFActiveEffectBindings X0TypeEnvironment X0ConnectionEquations.
Module DecoderRedirectCancelStep.












Definition fields:seq(VarOrder.T*fgtyp):=[::(1861%num,Fuint 4)].
Lemma initial_types:all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames:all(fun kv=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1)lo_module_0_stmts)fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma source_nonregister: ~~(1861%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma source_pending:List.In lo_module_0_stmt_15568(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(121,80)Logic.eq_refl).
 - exact source_nonregister.
Qed.
Local Opaque LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma source_type:TE.vtyp 1861%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
Proof.
 have /andP[Init _]:=initial_types. have /andP[Frame _]:=type_frames.
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Init. move/eqP:Init=>Init.
 exact(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view 1861%num(Fuint 4)Init Frame).
Qed.
Theorem actual_decoder_flush:
 Store.acc 1876%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 have[_ Payload]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51585%num _
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(74,31)51585%num(@Emux VarOrder.T(@Eref VarOrder.T 46584%num)(@Econst VarOrder.T(Fuint 4)[::true;true;true;true])(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Payload.
 cbn[LoFirrtl.type_of_fexpr]in Payload.
 have Source:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46599%num 51585%num 4 ltac:(apply FetchRedirectCancellation.FetchRedirectCancellation.control_equation_pending;cbn[FetchRedirectCancellation.FetchRedirectCancellation.control_equation_statements List.In];tauto)
 ltac:(apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type;cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1861%num 46599%num 4 source_pending source_type.
 have Extract:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 1876%num 1861%num 1 1(483,1)(erefl _)(erefl true).
 rewrite Extract Alias Source Payload.
 case:(is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Lemma frontend_remember_redirect entry last:
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 FrontendCFConsumeOrder.FrontendCFConsumeOrder.remember(ActualRegisterLane.ActualRegisterLane.lane_store view)entry last=last.
Proof.
 move=>Redirect. have Flush:=proj1(proj2(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view)).
 unfold FrontendCFConsumeOrder.FrontendCFConsumeOrder.remember,FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed. rewrite Flush Redirect /= ?andbF. reflexivity.
Qed.
End Actual.
Theorem decoder_cancel choices initial whole before after origins items:
 DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow choices initial whole before origins items ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow choices initial whole after
 (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins)[::].
Proof.
 move=>Flow Link Eval Redirect.
 have[valid[r0[r1[flush[Control Next]]]]]:=DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.link_flow choices initial whole before after origins items Flow Link Eval.
 have Flush:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 1876%num(Fuint 1)[::flush]
 (proj1(proj2(proj2(proj2 Control))))ltac:(cbn[DUTQueueDequeueControl.DUTQueueDequeueControl.frontier List.In];tauto).
 have Actual:=actual_decoder_flush(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
 rewrite(proj2 Flush)Redirect in Actual. have Cancel:flush=true by injection Actual.
 unfold DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.mutation in Next. rewrite Cancel orbT in Next. exact Next.
Qed.
(* This actual same-run cancellation state clears active instruction debts,
   while intentionally making no claim that the physical saved carry clears. *)
Theorem actual_cancel choices initial whole before after records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 exists origins last,
 DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow choices initial whole after origins[::] /\FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow choices initial whole after None last.
Proof.
 move=>Execution Link Eval Redirect.
 have[origins[items Flow]]:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.actual_prefix choices initial whole before records Execution.
 have[entry[last Front]]:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.actual_prefix choices initial whole before records Execution.
 eexists. exists last. split.
 - exact(decoder_cancel choices initial whole before after origins items Flow Link Eval Redirect).
 - have Next:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.step choices initial whole before after entry last Front Link Eval.
   rewrite(FetchRedirectCancellation.FetchRedirectCancellation.redirect_cancels_frontend(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)entry Redirect)
    (frontend_remember_redirect(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)entry last Redirect)in Next.
   exact Next.
Qed.
Print Assumptions actual_cancel.
End DecoderRedirectCancelStep.
