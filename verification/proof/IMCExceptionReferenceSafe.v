From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCLegalReferenceMemoryNormalization ReferenceSoftwareCSRIMCLegalStrictRun IMCLegalMemoryReferencePartner IMCNoExceptionMemoryAlignment IMNoExceptionMemoryReachedPoint FrontendIMCLegalInstructionDomain FrontendIMCStrictJointRun ReferenceMemoryForwardValidMask ReferenceMemoryForwardValidPartner ActualReferenceReset MemoryQueueResetReference MemorySuccessfulReferenceSafetyV2 EXMemoryCheckerIssueWord EXTokenHistoryValidity EXFunctionHistoryRaw.
Module IMCExceptionReferenceSafe.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem reached_unblocked choices inputs initial id source:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked source=false.
Proof.
 move=>Init Domain Reached.
 have[current[records[Execution[Cycle Source]]]]:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover choices inputs initial id source Init Reached.
 have Satp:=ReferenceSoftwareCSRIMCLegalStrictRun.ReferenceSoftwareCSRIMCLegalStrictRun.actual_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)Init Domain current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp.
 rewrite Source. apply IMCLegalReferenceMemoryNormalization.IMCLegalReferenceMemoryNormalization.root_zero_unblocked.
 exact(IMCLegalReferenceMemoryNormalization.IMCLegalReferenceMemoryNormalization.actual_satp_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Satp).
Qed.
Theorem observed_owner_safe q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)
 tokens stores entry labels cache query output owner issue r:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->stores owner=Some issue ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->andB(low 32(Store.acc 8378%num issue))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 (is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
  is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
  is_zero(Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 MemorySuccessfulReferenceSafety.MemorySuccessfulReferenceSafety.safe_observation issue(ActualRegisterLane.ActualRegisterLane.lane_store view)r.
Proof.
 move=>Init Domain History Slot Recorded Normal Member Pattern Clear.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached q choices initial _ k states tokens stores entry labels cache query output History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Unblocked:=reached_unblocked choices inputs initial k(ActualRegisterLane.ActualRegisterLane.lane_store view)Init Domain Reached.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial _ k states tokens stores entry labels cache query output History.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache q choices k states tokens stores entry labels cache query output Pipeline.
 have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue q choices k states tokens stores entry labels cache Cache.
 have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint q choices k states tokens stores entry labels Queue.
 have Origin:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.projects_same_origin choices k states tokens stores entry Joint.
 have TokenHistory:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores Origin.
 have[_[_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens TokenHistory(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Checker:is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite Slot in Valid. change(true= ~~is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Valid.
   case Zero:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Valid;first discriminate. exact Zero. }
 have[other[At Raw]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k states tokens stores(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)owner Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)Slot.
 rewrite Recorded in At. inversion At;subst other.
 have RawPattern:andB(low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r.
 { by rewrite Raw(low_low _ (leqnn 32)). }
 have[current[records[Execution[Cycle Source]]]]:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover choices inputs initial k(ActualRegisterLane.ActualRegisterLane.lane_store view)Init Reached.
 have[_ RawIM]:=FrontendIMCStrictJointRun.FrontendIMCStrictJointRun.valid_imc_at_point choices _ initial _ Init Domain current records Execution.
 have CheckerAt:is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false.
 { by rewrite -Source. }
 have Allowed:=RawIM CheckerAt. rewrite -Source in Allowed.
 have PartnerLegal:=IMCLegalMemoryReferencePartner.IMCLegalMemoryReferencePartner.imc_matched_partner_legal _ r Allowed Member RawPattern.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view. cbn zeta in Decode. rewrite Checker Unblocked in Decode.
 have LegalDecoded:ReferenceMemoryForwardValidPartner.ReferenceMemoryForwardValidPartner.legal_rd r(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { unfold ReferenceMemoryForwardValidPartner.ReferenceMemoryForwardValidPartner.legal_rd.
   destruct(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r)as[partner|]in PartnerLegal|-*;last exact I.
   rewrite Decode Raw.
   move:PartnerLegal. rewrite Raw(low_low _ (leqnn 32)). exact(fun X=>X). }
 have Guard:=ReferenceMemoryForwardValidPartner.ReferenceMemoryForwardValidPartner.actual_class_guard view r Member LegalDecoded ltac:(rewrite Decode;exact RawPattern).

 have Reset:is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal view).
   rewrite -(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset view q). exact Normal. }
 have Alignment:=IMCNoExceptionMemoryAlignment.IMCNoExceptionMemoryAlignment.selected_alignment view r Member Clear Reset Checker ltac:(by rewrite Guard).
 split;first exact Unblocked. split;last exact Alignment.
 move:PartnerLegal. rewrite Raw(low_low _ (leqnn 32)). exact(fun X=>X).
Qed.
Print Assumptions reached_unblocked.
Print Assumptions observed_owner_safe.
End IMCExceptionReferenceSafe.
