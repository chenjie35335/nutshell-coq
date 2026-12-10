From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTDecoderFIFOIssueStep FrontendCFConsumeOrder FetchRedirectCancellation DUTFrontendPipelineFields ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves ReferenceRFActiveEffectBindings X0TypeEnvironment X0ConnectionEquations.
Module DecoderRedirectCancelStep.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module F:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.
Module I:=DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.
Module CF:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.
Module R:=FetchRedirectCancellation.FetchRedirectCancellation.
Module H:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Definition fields:seq(VarOrder.T*fgtyp):=[::(1861%num,Fuint 4)].
Lemma initial_types:all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames:all(fun kv=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1)lo_module_0_stmts)fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma source_nonregister: ~~(1861%num \in C.reg_ids lo_module_0_stmts)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma source_pending:List.In lo_module_0_stmt_15568(C.pending lo_module_0_stmts).
Proof.
 unfold C.pending. apply List.filter_In. split.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(121,80)Logic.eq_refl).
 - exact source_nonregister.
Qed.
Local Opaque C.pending C.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma source_type:TE.vtyp 1861%num(V.view_types view)=Fuint 4.
Proof.
 have /andP[Init _]:=initial_types. have /andP[Frame _]:=type_frames.
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Init. move/eqP:Init=>Init.
 exact(A.lane_type_from_frame view 1861%num(Fuint 4)Init Frame).
Qed.
Theorem actual_decoder_flush:
 Store.acc 1876%num(A.lane_store view)=[:: ~~is_zero(Store.acc 46584%num(A.lane_store view))].
Proof.
 have[_ Payload]:=P.node_legacy choices phase[::] _ _ 51585%num _
 (M.equation view(74,31)51585%num(@Emux VarOrder.T(@Eref VarOrder.T 46584%num)(@Econst VarOrder.T(Fuint 4)[::true;true;true;true])(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite P.value_mux !P.value_ref !P.value_literal in Payload.
 cbn[LoFirrtl.type_of_fexpr]in Payload.
 have Source:=A.lane_reference_connection view 46599%num 51585%num 4 ltac:(apply R.control_equation_pending;cbn[R.control_equation_statements List.In];tauto)
 ltac:(apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type;cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 have Alias:=A.lane_reference_connection view 1861%num 46599%num 4 source_pending source_type.
 have Extract:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 1876%num 1861%num 1 1(483,1)(erefl _)(erefl true).
 rewrite Extract Alias Source Payload.
 case:(is_zero(Store.acc 46584%num(A.lane_store view)));reflexivity.
Qed.
Lemma frontend_remember_redirect entry last:
 is_zero(Store.acc 46584%num(A.lane_store view))=false ->
 CF.remember(A.lane_store view)entry last=last.
Proof.
 move=>Redirect. have Flush:=proj1(proj2(R.actual_flushes view)).
 unfold CF.remember,CF.consumed. rewrite Flush Redirect /= ?andbF. reflexivity.
Qed.
End Actual.
Theorem decoder_cancel choices initial whole before after origins items:
 F.flow choices initial whole before origins items ->E.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(E.cycle choices after))1[::lo_module_0]0%num[::](E.states choices before)(E.inputs choices after)false=Some(E.states choices after) ->
 is_zero(Store.acc 46584%num(A.lane_store(E.actual choices before)))=false ->
 F.flow choices initial whole after
 (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(E.cycle choices before)(V.view_types(E.actual choices before))(A.lane_store(E.actual choices before))origins)[::].
Proof.
 move=>Flow Link Eval Redirect.
 have[valid[r0[r1[flush[Control Next]]]]]:=I.link_flow choices initial whole before after origins items Flow Link Eval.
 have Flush:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 1876%num(Fuint 1)[::flush]
 (proj1(proj2(proj2(proj2 Control))))ltac:(cbn[DUTQueueDequeueControl.DUTQueueDequeueControl.frontier List.In];tauto).
 have Actual:=actual_decoder_flush(E.actual choices before).
 rewrite(proj2 Flush)Redirect in Actual. have Cancel:flush=true by injection Actual.
 unfold I.mutation in Next. rewrite Cancel orbT in Next. exact Next.
Qed.
(* This actual same-run cancellation state clears active instruction debts,
   while intentionally making no claim that the physical saved carry clears. *)
Theorem actual_cancel choices initial whole before after records:
 S.execution choices initial whole before records ->E.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(E.cycle choices after))1[::lo_module_0]0%num[::](E.states choices before)(E.inputs choices after)false=Some(E.states choices after) ->
 is_zero(Store.acc 46584%num(A.lane_store(E.actual choices before)))=false ->
 exists origins last,
 F.flow choices initial whole after origins[::] /\CF.flow choices initial whole after None last.
Proof.
 move=>Execution Link Eval Redirect.
 have[origins[items Flow]]:=F.actual_prefix choices initial whole before records Execution.
 have[entry[last Front]]:=CF.actual_prefix choices initial whole before records Execution.
 eexists. exists last. split.
 - exact(decoder_cancel choices initial whole before after origins items Flow Link Eval Redirect).
 - have Next:=CF.step choices initial whole before after entry last Front Link Eval.
   rewrite(R.redirect_cancels_frontend(E.actual choices before)(E.cycle choices before)entry Redirect)
    (frontend_remember_redirect(E.actual choices before)entry last Redirect)in Next.
   exact Next.
Qed.
Print Assumptions actual_cancel.
End DecoderRedirectCancelStep.
