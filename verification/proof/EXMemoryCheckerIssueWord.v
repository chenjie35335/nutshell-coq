From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CheckerIssueStoreOrigin EXFunctionJointHistory MscratchInstructionFields DUTMemoryRequestDescriptor.
Module EXMemoryCheckerIssueWord.
Lemma checker_word_low word : EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word word=low 32 word.
Proof.
 change(MscratchInstructionFields.MscratchInstructionFields.checker_expression word=low 32 word).
 by rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low DUTMemoryRequestDescriptor.DUTMemoryRequestDescriptor.low32_fit64.
Qed.
Theorem actual_checker_issue_word choices k states tokens stores state owner :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->LoCircuit.LoCircuit.state_at [::] states=Some state ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists issue,stores owner=Some issue /\ Store.acc 9773%num(LoCircuit.LoCircuit.current_values state)=low 32(Store.acc 8378%num issue).
Proof.
 move=> History Root Slot.
 have [issue At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_ [_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words state Root.
 have Word:=Instructions owner Slot.
 rewrite(Projection owner)At in Word. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Word.
 exists issue. split;first exact At. by rewrite Word checker_word_low.
Qed.
Print Assumptions actual_checker_issue_word.
End EXMemoryCheckerIssueWord.
