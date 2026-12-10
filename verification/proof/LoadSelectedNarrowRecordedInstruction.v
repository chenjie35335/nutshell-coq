From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require ReferenceNarrowLoadOperandSum LoadRFWriteCompatibility LoadReceiptLDOffsetPrefix ReferenceInstructionNormalization EXMemoryCheckerIssueWord ReferenceRFEventReads PipelineResetCoherence EXWBCheckerOrderedHistory EXFunctionHistoryRaw EXMemoryReportJointWitness.
Module LoadSelectedNarrowRecordedInstruction.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module O:=EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module N:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.
Module I:=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.
Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Lemma checker_active(kind:K.kind) {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc(NS.guard kind)(A.lane_store view))=false ->is_zero(Store.acc 9772%num(A.lane_store view))=false.
Proof.
 move=>Selected. have Pattern:=NS.selected_pattern view kind Selected.
 have Decode:=N.actual_decode view.
 change(Store.acc 14936%num(A.lane_store view)=if is_zero(Store.acc 9772%num(A.lane_store view))then zeros 32 else if N.blocked(A.lane_store view)then from_nat 32 19 else Store.acc 9773%num(A.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(A.lane_store view)))in Decode;last exact Valid.
 rewrite Decode in Pattern. destruct kind;vm_compute in Pattern;discriminate Pattern.
Qed.
Theorem selected_owner_reset(kind:K.kind) choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:V.edge_view choices(F.Cycle k)older i0 s0)
 (after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1):
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NS.guard kind)(A.lane_store after))=false ->
 exists owner,T.checker_token(T.advance_tokens k(A.lane_store before)tokens)=Some owner /\is_zero(Store.acc 1297%num(A.lane_store before))=true.
Proof.
 move=>Evaluate Selected. have Valid:=checker_active kind after Selected.
 have[owner Slot]:=CSRRFTrackedActiveOwner.CSRRFTrackedActiveOwner.active_checker_owner choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate Valid.
 exists owner. split;first exact Slot.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle k)older i0 s0 before.
 change((if is_zero(Store.acc 7922%num(A.lane_store before))then T.wb_token tokens else None)=Some owner)in Slot.
 rewrite CheckerReset in Slot. destruct(is_zero(Store.acc 1297%num(A.lane_store before)));first reflexivity. discriminate Slot.
Qed.
Lemma selected_unblocked(kind:K.kind) {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc(NS.guard kind)(A.lane_store view))=false ->N.blocked(A.lane_store view)=false.
Proof.
 move=>Selected.
 have Pattern:=NS.selected_pattern view kind Selected.
 have Valid:=checker_active kind view Selected.
 have Decode:=N.actual_decode view.
 change(Store.acc 14936%num(A.lane_store view)=if is_zero(Store.acc 9772%num(A.lane_store view))then zeros 32 else if N.blocked(A.lane_store view)then from_nat 32 19 else Store.acc 9773%num(A.lane_store view))in Decode.
 rewrite Valid in Decode. case Blocked:(N.blocked(A.lane_store view))in Decode;last exact Blocked.
 rewrite Decode in Pattern. destruct kind;vm_compute in Pattern;discriminate Pattern.
Qed.

Theorem selected_same_wb_instruction(kind:K.kind) choices k older i0 s0 i1 s1 tokens stores events
 (before:V.edge_view choices(F.Cycle k)older i0 s0)
 (after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1)owner issue:
 ledger_history choices k s0 tokens stores events ->
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NS.guard kind)(A.lane_store after))=false ->
 T.wb_token tokens=Some owner ->stores owner=Some issue ->
 I.pattern(K.code kind)(Store.acc 8378%num issue).
Proof.
 move=>Ledger Run Selected WB Recorded.
 have[actual[Checker Reset]]:=selected_owner_reset kind
  choices k older i0 s0 i1 s1 tokens stores events Ledger before after Run Selected.
 have CheckerSlot:=Checker.
 change((if is_zero(Store.acc 7922%num(A.lane_store before))then T.wb_token tokens else None)=Some actual)in Checker.
 have[_ ResetAlias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle k)older i0 s0 before.
 rewrite ResetAlias Reset WB in Checker. injection Checker as Same. subst actual.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens
  (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores Origin).
 have Bound:O.bounded k(T.wb_token tokens).
 { unfold O.token_order in Order. tauto. }
 unfold O.bounded in Bound. rewrite WB in Bound.
 have Age:owner<k by apply/ltP;exact Bound.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Run.
 have NextOrigin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[actual_issue[NextRecorded Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word
  choices k.+1 s1(T.advance_tokens k(A.lane_store before)tokens)(H.record_issue k(A.lane_store before)stores)
  (V.view_state after)owner NextOrigin(V.view_root after)CheckerSlot.
 rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k(A.lane_store before)stores owner Age)Recorded in NextRecorded.
 injection NextRecorded as Same. subst actual_issue.
 have Valid:=checker_active kind after Selected.
 have Unblocked:=selected_unblocked kind after Selected.
 have Decode:=N.actual_decode after.
 change(Store.acc 14936%num(A.lane_store after)=if is_zero(Store.acc 9772%num(A.lane_store after))then zeros 32 else if N.blocked(A.lane_store after)then from_nat 32 19 else Store.acc 9773%num(A.lane_store after))in Decode.
 rewrite Valid Unblocked in Decode.
 have Pattern:=NS.selected_pattern after kind Selected.
 unfold I.pattern in Pattern|-*.
 rewrite Decode Word(low_low _ (leqnn 32))in Pattern. exact Pattern.
Qed.
Print Assumptions selected_same_wb_instruction.
End LoadSelectedNarrowRecordedInstruction.
