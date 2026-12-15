From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require ReferenceNarrowLoadOperandSum ReferenceInstructionNormalization EXMemoryCheckerIssueWord ReferenceRFEventReads PipelineResetCoherence EXWBCheckerOrderedHistory EXFunctionHistoryRaw EXMemoryReportJointWitness CSRRFTrackedActiveOwner.
Module LoadSelectedNarrowRecordedInstruction.











Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Lemma checker_active(kind:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind) {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc(NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Selected. have Pattern:=NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.selected_pattern view kind Selected.
 have Decode:=NutProof.ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if NutProof.ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode;last exact Valid.
 rewrite Decode in Pattern. destruct kind;vm_compute in Pattern;discriminate Pattern.
Qed.
Theorem selected_owner_reset(kind:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind) choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists owner,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
Proof.
 move=>Evaluate Selected. have Valid:=checker_active kind after Selected.
 have[owner Slot]:=CSRRFTrackedActiveOwner.CSRRFTrackedActiveOwner.active_checker_owner choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate Valid.
 exists owner. split;first exact Slot.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before.
 change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Slot.
 rewrite CheckerReset in Slot. destruct(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity. discriminate Slot.
Qed.
Lemma selected_unblocked(kind:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind) {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc(NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
Proof.
 move=>Selected.
 have Pattern:=NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.selected_pattern view kind Selected.
 have Valid:=checker_active kind view Selected.
 have Decode:=NutProof.ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if NutProof.ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 rewrite Valid in Decode. case Blocked:(NutProof.ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Blocked.
 rewrite Decode in Pattern. destruct kind;vm_compute in Pattern;discriminate Pattern.
Qed.

Theorem selected_same_wb_instruction(kind:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind) choices k older i0 s0 i1 s1 tokens stores events
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner issue:
 ledger_history choices k s0 tokens stores events ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner ->stores owner=Some issue ->
 NutProof.MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern(NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.code kind)(Store.acc 8378%num issue).
Proof.
 move=>Ledger Run Selected WB Recorded.
 have[actual[Checker Reset]]:=selected_owner_reset kind
  choices k older i0 s0 i1 s1 tokens stores events Ledger before after Run Selected.
 have CheckerSlot:=Checker.
 change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some actual)in Checker.
 have[_ ResetAlias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before.
 rewrite ResetAlias Reset WB in Checker. injection Checker as Same. subst actual.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens
  (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores Origin).
 have Bound:NutProof.EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded k(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens).
 { unfold NutProof.EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order in Order. tauto. }
 unfold NutProof.EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in Bound. rewrite WB in Bound.
 have Age:owner<k by apply/ltP;exact Bound.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Run.
 have NextOrigin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[actual_issue[NextRecorded Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word
  choices k.+1 s1(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores)
  (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)owner NextOrigin(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root after)CheckerSlot.
 rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner Age)Recorded in NextRecorded.
 injection NextRecorded as Same. subst actual_issue.
 have Valid:=checker_active kind after Selected.
 have Unblocked:=selected_unblocked kind after Selected.
 have Decode:=NutProof.ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode after.
 change(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))then zeros 32 else if NutProof.ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)then from_nat 32 19 else Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))in Decode.
 rewrite Valid Unblocked in Decode.
 have Pattern:=NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.selected_pattern after kind Selected.
 unfold NutProof.MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern in Pattern|-*.
 rewrite Decode Word(low_low _ (leqnn 32))in Pattern. exact Pattern.
Qed.
Print Assumptions selected_same_wb_instruction.
End LoadSelectedNarrowRecordedInstruction.
