From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require EXFunctionHistoryRaw EXTokenHistoryValidity EXWBCheckerInstructionHistory MscratchInstructionFields EXFunctionJointHistory CheckerIssueStoreOrigin ParameterizedRFTransitionCone MemoryQueueReferenceDequeue ReferenceMemoryForwardValid.
Module EXMemoryRecordedReferenceReady.
(* DUTMemoryRequestDescriptor.v, lines 14-15. *)
Local Lemma low32_fit64 word : low 32(LoCircuit.LoCircuit.fit(Fuint 64)word)=low 32 word.
Proof. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(@low_low word 32 64 Logic.eq_refl). Qed.

(* EXMemoryCheckerIssueWord.v, lines 8-25. *)
Local Lemma checker_word_low word : EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word word=low 32 word.
Proof.
 change(MscratchInstructionFields.MscratchInstructionFields.checker_expression word=low 32 word).
 by rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low low32_fit64.
Qed.
Local Theorem actual_checker_issue_word choices k states tokens stores state owner :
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

Definition queue_write(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue):bool := match q with MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue=>false|MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue=>true end.
Section Edge.
Context {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.ActualRegisterLane.lane_store view.
Theorem recorded_reference_ready k tokens stores owner issue r q :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores -> EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner -> stores owner=Some issue ->
 List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors -> ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write r=queue_write q ->
 andB(low 32(Store.acc 8378%num issue))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked store=false ->
 (match ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r return Prop with None=>True |Some _=>extract 11 7(low 32(Store.acc 8378%num issue))<>zeros 5 end) ->
 ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.required_alignment(ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_alignment r) store ->
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q store=true.
Proof.
 move=> History Slot Recorded Member Kind Pattern Unblocked Legal Aligned.
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History.
 have [_ [_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens Tokens (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Checker:is_zero(Store.acc 9772%num store)=false.
 { rewrite Slot in Valid.
   change (true= ~~is_zero(Store.acc 9772%num store)) in Valid.
   case Zero:(is_zero(Store.acc 9772%num store)) in Valid; first discriminate.
   exact Zero. }
 have [other [At Raw]]:=actual_checker_issue_word choices k states tokens stores (ActualFlatEdgeView.ActualFlatEdgeView.view_state view) owner History (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) Slot.
 rewrite Recorded in At. inversion At; subst other.
 have RawPattern:andB(low 32(Store.acc 9773%num store))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r.
 { by rewrite Raw (low_low _ (leqnn 32)). }
 have RawLegal:(match ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r return Prop with None=>True |Some _=>extract 11 7(Store.acc 9773%num store)<>zeros 5 end).
 { rewrite Raw. exact Legal. }
 have Active:=ReferenceMemoryForwardValid.ReferenceMemoryForwardValid.actual_valid_from_raw_instruction view r Member Checker Unblocked RawLegal RawPattern Aligned.
 rewrite Kind in Active.
 destruct q.
 - change (is_zero(Store.acc 8781%num store)=false) in Active.
   change (~~is_zero(Store.acc 8781%num store)=true). by rewrite Active.
 - change (is_zero(Store.acc 8774%num store)=false) in Active.
   change (~~is_zero(Store.acc 8774%num store)=true). by rewrite Active.
Qed.
End Edge.
Print Assumptions recorded_reference_ready.
End EXMemoryRecordedReferenceReady.
