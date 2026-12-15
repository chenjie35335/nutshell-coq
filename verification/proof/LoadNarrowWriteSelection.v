From Coq Require Import List ZArith PeanoNat.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require ReferenceNarrowDestination ReferenceNarrowLoadOperandSum DUTLoadFormatGuards LoadSelectedNarrowRecordedInstruction.
From NutProof Require Import NutCoreModel ActualRegisterLane.

From NutProof Require EXMemoryReportExecutionAncestor.
Module LoadNarrowWriteSelection.












Definition store {choices}(point:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.




Lemma same_wb_reference_rd(kind:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind) choices k older i0 s0 i1 s1 tokens stores events
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner issue:
 ledger_history choices k s0 tokens stores events ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner ->stores owner=Some issue ->
 Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=extract 11 7(Store.acc 8378%num issue).
Proof.
 move=>Ledger Evaluate Selected WB Recorded.
 have[actual[Checker Reset]]:=NutProof.LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.selected_owner_reset kind
  choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Selected.
 have Slot:=Checker.
 change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some actual)in Checker.
 have[_ Alias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before.
 rewrite Alias Reset WB in Checker. injection Checker as Same. subst actual.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[last[_[_[Bound _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens
  (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores Origin).
 have RecordedNext:NutProof.EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue.
 { rewrite(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ owner Bound WB). exact Recorded. }
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have NextOrigin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[actual_issue[At Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word
  choices k.+1 s1 _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)owner NextOrigin(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root after)Slot.
 rewrite RecordedNext in At. injection At as Same. subst actual_issue.
 rewrite(ReferenceNarrowDestination.ReferenceNarrowDestination.actual_field kind after Selected)Word.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl).
Qed.

Print Assumptions same_wb_reference_rd.
End LoadNarrowWriteSelection.
