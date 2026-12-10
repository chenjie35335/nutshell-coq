From Coq Require Import List ZArith PeanoNat.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require ReferenceNarrowDestination ReferenceNarrowLoadOperandSum DUTLoadFormatGuards LoadSelectedNarrowRecordedInstruction.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadAcceptedWriteIntent LoadRecordedWritebackFields ReferenceLDDestination LoadSynchronizedLDHeadData LoadLDResponseFunction.
Module LoadNarrowWriteSelection.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module SC:=LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.
Module Merge:=LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module L:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Cause:=LoadReceiptRequestCause.LoadReceiptRequestCause.
Module E:=EXFunctionHistory.EXFunctionHistory.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module Sel:=LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.
Lemma same_wb_reference_rd(kind:K.kind) choices k older i0 s0 i1 s1 tokens stores events
 (before:V.edge_view choices(F.Cycle k)older i0 s0)(after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1)owner issue:
 ledger_history choices k s0 tokens stores events ->
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NS.guard kind)(A.lane_store after))=false ->
 T.wb_token tokens=Some owner ->stores owner=Some issue ->
 Store.acc 15936%num(A.lane_store after)=extract 11 7(Store.acc 8378%num issue).
Proof.
 move=>Ledger Evaluate Selected WB Recorded.
 have[actual[Checker Reset]]:=Sel.selected_owner_reset kind
  choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Selected.
 have Slot:=Checker.
 change((if is_zero(Store.acc 7922%num(A.lane_store before))then T.wb_token tokens else None)=Some actual)in Checker.
 have[_ Alias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle k)older i0 s0 before.
 rewrite Alias Reset WB in Checker. injection Checker as Same. subst actual.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[last[_[_[Bound _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens
  (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores Origin).
 have RecordedNext:E.record_issue k(A.lane_store before)stores owner=Some issue.
 { rewrite(E.record_issue_old k _ stores _ owner Bound WB). exact Recorded. }
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have NextOrigin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[actual_issue[At Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word
  choices k.+1 s1 _ _ (V.view_state after)owner NextOrigin(V.view_root after)Slot.
 rewrite RecordedNext in At. injection At as Same. subst actual_issue.
 rewrite(ReferenceNarrowDestination.ReferenceNarrowDestination.actual_field kind after Selected)Word.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl).
Qed.

Print Assumptions same_wb_reference_rd.
End LoadNarrowWriteSelection.
