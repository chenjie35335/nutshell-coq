From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendCFConsumeOrder FrontendIMInstructionDomain IBFCapturedIMWord IBFHalfwordPCContract FrontendCaptureFetchQueueOwner FetchRedirectCancellation DUTIBFControlFields FetchQueueFields DUTFrontendPipelineBits DUTFrontendPipelineStep DUTFrontendPipelineControlView IMNoExceptionActualPoint ReferenceRFActiveEffectBindings MscratchWriteOwnerSignal IBFIdleOddNoValid.
Module IMCFCaptureControlFacts.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module F:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.
Module H:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module W:=DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module R:=FetchRedirectCancellation.FetchRedirectCancellation.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition capturing store:Prop:=is_zero(Store.acc 1343%num store)=true /\
 is_zero(Store.acc 47254%num store)=true /\is_zero(Store.acc 47215%num store)=false.
Definition reset_statements:seq C.stmt:=[::lo_module_0_stmt_15595;lo_module_0_stmt_15725].
Lemma reset_filters:all(fun st=>match st with Sfcnct id _=> ~~(id \in C.reg_ids lo_module_0_stmts)|_=>false end)reset_statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma reset_pending st:List.In st reset_statements ->List.In st(C.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold C.pending. apply List.filter_In. split.
 - cbn[reset_statements List.In]in Member. destruct Member as[<-|[<-|Impossible]].
   + exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(121,107)Logic.eq_refl).
   + exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(122,109)Logic.eq_refl).
   + contradiction Impossible.
 - have Keep:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ reset_filters Member.
   destruct st;try discriminate Keep;exact Keep.
Qed.
Local Opaque C.pending C.type_env TE.vtyp.
Theorem actual_capture choices initial whole current records:
 S.execution choices initial whole current records ->D.domain choices initial whole ->
 capturing(A.lane_store(P.actual choices current)) ->
 Store.acc 46226%num(A.lane_store(P.actual choices current))=[::true] /\
 Store.acc 46490%num(A.lane_store(P.actual choices current))=[::true] /\
 Store.acc 51324%num(A.lane_store(P.actual choices current))=[::false] /\
 Store.acc 46570%num(A.lane_store(P.actual choices current))=[::true] /\
 Store.acc 46488%num(A.lane_store(P.actual choices current))=[::false] /\
 is_zero(Store.acc 46571%num(A.lane_store(P.actual choices current)))=true /\
 Store.acc 46399%num(A.lane_store(P.actual choices current))=[::false] /\
 Store.acc 46316%num(A.lane_store(P.actual choices current))=[::false].
Proof.
 move=>Execution Domain[Reset[Flush Capture]].
 have[entry[last Flow]]:=F.actual_prefix choices initial whole current records Execution.
 have[History _]:=F.flow_facts choices initial whole current entry last Flow.
 have[Old _]:=H.history_correspondence choices(P.cycle choices current)(P.states choices current)entry History(V.view_state(P.actual choices current))(V.view_root(P.actual choices current)).
 have[iv[ready[consume[flush[reset[Front ResetWord]]]]]]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.actual_frontier(P.actual choices current)(H.occupied entry)Old.
 have Grab:=DUTFrontendPipelineControl.DUTFrontendPipelineControl.control_value choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices current))[::] _ _ (H.occupied entry)iv ready consume flush 47215%num(Fuint 1)[::iv&&ready]Front(DUTFrontendPipelineControlView.DUTFrontendPipelineControlView.actual_equations _ _ _ _ _(P.actual choices current))ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.targets List.In];tauto).
 rewrite(proj2 Grab)in Capture. destruct iv,ready;try discriminate Capture.
 have Output:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ 46226%num(Fuint 1)[::true]Front ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 have ReadyIn:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ 46489%num(Fuint 1)[::true]Front ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 have ReadyAlias:=A.lane_reference_connection(P.actual choices current)46490%num 46489%num 1 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have OutReady:Store.acc 46490%num(A.lane_store(P.actual choices current))=[::true] by rewrite ReadyAlias(proj2 ReadyIn).
 have Event:W.capture_event choices(P.cycle choices current)(A.lane_store(P.actual choices current)).
 { exists(P.previous choices current),(P.inputs choices current),(P.states choices current),entry,(P.actual choices current).
   split;first exact History. split;first reflexivity. split;first exact Reset. split;first exact Flush.
   rewrite(proj2 Grab). reflexivity. }
 have Reach:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole current records Execution.
 have Word:=IBFCapturedIMWord.IBFCapturedIMWord.captured_word choices initial whole(P.cycle choices current)(A.lane_store(P.actual choices current))Domain Reach Event.
 have Ordinary:Store.acc 51324%num(A.lane_store(P.actual choices current))=[::false].
 { by rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.actual_compressed(P.actual choices current))/IBFHalfwordPCContract.IBFHalfwordPCContract.compressed Word eqxx. }
 have Active:=FrontendCaptureFetchQueueOwner.FrontendCaptureFetchQueueOwner.capture_requires_input choices(P.cycle choices current)(A.lane_store(P.actual choices current))Event.
 have InputAlias:=A.lane_reference_connection(P.actual choices current)46570%num 46569%num 1 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have InputSize:size(Store.acc 46570%num(A.lane_store(P.actual choices current)))= 1 by rewrite InputAlias Fit.fit_uint_low size_low.
 have[ib InputWord]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ InputSize.
 rewrite InputWord in Active. destruct ib;last discriminate Active.
 have[QueueFlush[FrontFlush Mask]]:=R.actual_flushes(P.actual choices current).
 have Redirect:is_zero(Store.acc 46584%num(A.lane_store(P.actual choices current)))=true.
 { rewrite FrontFlush in Flush. case Gate:(is_zero(Store.acc 46584%num(A.lane_store(P.actual choices current))));first reflexivity.
   rewrite Gate in Flush. discriminate Flush. }
 have IBFReset:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero(P.actual choices current)46571%num 1343%num ltac:(apply reset_pending;cbn[reset_statements List.In];tauto)Reset.
 have QReset:=A.lane_reference_connection(P.actual choices current)46399%num 1343%num 1 ltac:(apply reset_pending;cbn[reset_statements List.In];tauto)ltac:(apply FetchQueueFields.FetchQueueFields.field_type;cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
 rewrite ResetWord in Reset. destruct reset;first discriminate Reset.
 split;first exact(proj2 Output). split;first exact OutReady. split;first exact Ordinary.
 split;first exact InputWord. split;first by rewrite Mask Redirect.
 split;first exact IBFReset. split;first by rewrite QReset ResetWord.
 by rewrite QueueFlush Redirect.
Qed.
Print Assumptions actual_capture.
End IMCFCaptureControlFacts.
