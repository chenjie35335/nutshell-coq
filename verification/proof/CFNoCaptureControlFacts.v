From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCFCaptureControlFacts FrontendCFConsumeOrder DUTFrontendPipelineBits DUTFrontendPipelineStep DUTFrontendPipelineControlView FetchRedirectCancellation DUTIBFControlFields MscratchWriteOwnerSignal.
Module CFNoCaptureControlFacts.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module F:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.
Module H:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Module R:=FetchRedirectCancellation.FetchRedirectCancellation.
Definition canceled store:Prop:=is_zero(Store.acc 1343%num store)=false \/is_zero(Store.acc 47254%num store)=false.
Lemma classify store:canceled store \/IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing store \/
 (is_zero(Store.acc 1343%num store)=true /\is_zero(Store.acc 47254%num store)=true /\is_zero(Store.acc 47215%num store)=true).
Proof.
 unfold canceled,IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing.
 case:(is_zero(Store.acc 1343%num store));case:(is_zero(Store.acc 47254%num store));case:(is_zero(Store.acc 47215%num store));tauto.
Qed.
Lemma clear_frontend_mask{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 47254%num(A.lane_store view))=true ->
 Store.acc 46488%num(A.lane_store view)=[::false].
Proof.
 move=>Clear. have[_[Front Mask]]:=R.actual_flushes view.
 rewrite Front in Clear.
 case Gate:(is_zero(Store.acc 46584%num(A.lane_store view))).
 - by rewrite Mask Gate.
 - rewrite Gate in Clear. discriminate Clear.
Qed.
Theorem actual_no_capture choices initial whole current records:
 S.execution choices initial whole current records ->
 is_zero(Store.acc 1343%num(A.lane_store(P.actual choices current)))=true ->
 is_zero(Store.acc 47254%num(A.lane_store(P.actual choices current)))=true ->
 is_zero(Store.acc 47215%num(A.lane_store(P.actual choices current)))=true ->
 (lsb(Store.acc 46226%num(A.lane_store(P.actual choices current)))&&lsb(Store.acc 46490%num(A.lane_store(P.actual choices current))))=false /\
 Store.acc 46488%num(A.lane_store(P.actual choices current))=[::false] /\
 is_zero(Store.acc 46571%num(A.lane_store(P.actual choices current)))=true.
Proof.
 move=>Execution Reset Flush NoCapture.
 have[entry[last Flow]]:=F.actual_prefix choices initial whole current records Execution.
 have[History _]:=F.flow_facts choices initial whole current entry last Flow.
 have[Old _]:=H.history_correspondence choices(P.cycle choices current)(P.states choices current)entry History(V.view_state(P.actual choices current))(V.view_root(P.actual choices current)).
 have[iv[ready[consume[flush[reset[Front ResetWord]]]]]]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.actual_frontier(P.actual choices current)(H.occupied entry)Old.
 have Grab:=DUTFrontendPipelineControl.DUTFrontendPipelineControl.control_value choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices current))[::] _ _ (H.occupied entry)iv ready consume flush 47215%num(Fuint 1)[::iv&&ready]Front(DUTFrontendPipelineControlView.DUTFrontendPipelineControlView.actual_equations _ _ _ _ _(P.actual choices current))ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.targets List.In];tauto).
 have OutV:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ 46226%num(Fuint 1)[::iv]Front ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 have ReadyIn:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ 46489%num(Fuint 1)[::ready]Front ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 have ReadyAlias:=A.lane_reference_connection(P.actual choices current)46490%num 46489%num 1 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have OutR:Store.acc 46490%num(A.lane_store(P.actual choices current))=[::ready].
 { rewrite ReadyAlias(proj2 ReadyIn). by destruct ready. }
 have IBFReset:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero(P.actual choices current)46571%num 1343%num ltac:(apply IMCFCaptureControlFacts.IMCFCaptureControlFacts.reset_pending;cbn[IMCFCaptureControlFacts.IMCFCaptureControlFacts.reset_statements List.In];tauto)Reset.
 split.
 - rewrite(proj2 OutV)OutR /=. rewrite(proj2 Grab)in NoCapture.
   destruct iv,ready;try reflexivity;discriminate NoCapture.
 - exact(conj(clear_frontend_mask(P.actual choices current)Flush)IBFReset).
Qed.
Print Assumptions actual_no_capture.
End CFNoCaptureControlFacts.
