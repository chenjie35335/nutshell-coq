From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require CompressedMemoryDecodeSelection EXMemoryCheckerIssueWord ReferenceRFEventReads PipelineResetCoherence EXWBCheckerOrderedHistory EXFunctionHistoryRaw EXMemoryReportJointWitness CSRRFTrackedActiveOwner.
Module CompressedLoadSelectedInstruction.











Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Lemma checker_active op {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. move=>Selected. exact(proj1(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view op Selected)).
Qed.
Theorem selected_owner_reset op choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
Proof.
 move=>Evaluate Selected. have Valid:=checker_active op after Selected.
 have[owner Slot]:=CSRRFTrackedActiveOwner.CSRRFTrackedActiveOwner.active_checker_owner choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate Valid.
 exists owner. split;first exact Slot.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before.
 change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Slot.
 rewrite CheckerReset in Slot. destruct(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity. discriminate Slot.
Qed.
Theorem selected_same_wb_instruction op choices k older i0 s0 i1 s1 tokens stores events
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner issue:
 ledger_history choices k s0 tokens stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner ->stores owner=Some issue ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 8378%num issue) /\Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=low 32(Store.acc 8378%num issue).
Proof.
 move=>Ledger Run Selected WB Recorded.
 have[actual[Checker Reset]]:=selected_owner_reset op
  choices k older i0 s0 i1 s1 tokens stores events Ledger before after Run Selected.
 have CheckerSlot:=Checker.
 change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some actual)in Checker.
 have[_ ResetAlias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before.
 rewrite ResetAlias Reset WB in Checker. injection Checker as Same. subst actual.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens
  (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores Origin).
 have Bound:EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded k(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens).
 { unfold EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order in Order. tauto. }
 unfold EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in Bound. rewrite WB in Bound.
 have Age:owner<k by apply/ltP;exact Bound.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Run.
 have NextOrigin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[actual_issue[NextRecorded Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word
  choices k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores)
  (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)owner NextOrigin(ActualFlatEdgeView.ActualFlatEdgeView.view_root after)CheckerSlot.
 rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner Age)Recorded in NextRecorded.
 injection NextRecorded as Same. subst actual_issue.
 have[_ Decode]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction after op Selected.
 have Pattern:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_row op)after(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_member op)(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.selected_compare after op Selected).
 rewrite Decode Word(low_low _ (leqnn 32))in Pattern.
 split;[exact(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.from_low_match op _ Pattern)|exact Word].
Qed.

End CompressedLoadSelectedInstruction.
