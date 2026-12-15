From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCFCaptureControlFacts FrontendCFConsumeOrder DUTFrontendPipelineBits DUTFrontendPipelineStep DUTFrontendPipelineControlView FetchRedirectCancellation DUTIBFControlFields MscratchWriteOwnerSignal.
Module CFNoCaptureControlFacts.









Definition canceled store:Prop:=is_zero(Store.acc 1343%num store)=false \/is_zero(Store.acc 47254%num store)=false.
Lemma classify store:canceled store \/IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing store \/
 (is_zero(Store.acc 1343%num store)=true /\is_zero(Store.acc 47254%num store)=true /\is_zero(Store.acc 47215%num store)=true).
Proof.
 unfold canceled,IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing.
 case:(is_zero(Store.acc 1343%num store));case:(is_zero(Store.acc 47254%num store));case:(is_zero(Store.acc 47215%num store));tauto.
Qed.
Lemma clear_frontend_mask{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 47254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Clear. have[_[Front Mask]]:=NutProof.FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view.
 rewrite Front in Clear.
 case Gate:(is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Mask Gate.
 - rewrite Gate in Clear. discriminate Clear.
Qed.
Theorem actual_no_capture choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 1343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 is_zero(Store.acc 47254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 is_zero(Store.acc 47215%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))=false /\
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false] /\
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
Proof.
 move=>Execution Reset Flush NoCapture.
 have[entry[last Flow]]:=NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.actual_prefix choices initial whole current records Execution.
 have[History _]:=NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow_facts choices initial whole current entry last Flow.
 have[Old _]:=NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history_correspondence choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)entry History(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
 have[iv[ready[consume[flush[reset[Front ResetWord]]]]]]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.actual_frontier(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.occupied entry)Old.
 have Grab:=DUTFrontendPipelineControl.DUTFrontendPipelineControl.control_value choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))[::] _ _ (NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.occupied entry)iv ready consume flush 47215%num(Fuint 1)[::iv&&ready]Front(DUTFrontendPipelineControlView.DUTFrontendPipelineControlView.actual_equations _ _ _ _ _(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.targets List.In];tauto).
 have OutV:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ 46226%num(Fuint 1)[::iv]Front ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 have ReadyIn:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ 46489%num(Fuint 1)[::ready]Front ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 have ReadyAlias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)46490%num 46489%num 1 ltac:(eapply NutProof.DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have OutR:Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::ready].
 { rewrite ReadyAlias(proj2 ReadyIn). by destruct ready. }
 have IBFReset:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)46571%num 1343%num ltac:(apply IMCFCaptureControlFacts.IMCFCaptureControlFacts.reset_pending;cbn[IMCFCaptureControlFacts.IMCFCaptureControlFacts.reset_statements List.In];tauto)Reset.
 split.
 - rewrite(proj2 OutV)OutR /=. rewrite(proj2 Grab)in NoCapture.
   destruct iv,ready;try reflexivity;discriminate NoCapture.
 - exact(conj(clear_frontend_mask(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Flush)IBFReset).
Qed.
Print Assumptions actual_no_capture.
End CFNoCaptureControlFacts.
