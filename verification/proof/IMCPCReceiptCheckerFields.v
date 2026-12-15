From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMNoExceptionSelectedArithmeticWB IMStrictCheckerOwnerWindow EXTokenHistoryValidity EXWBCheckerOrderedHistory EXFunctionHistoryRaw EXFunctionJointHistory MscratchInstructionFields.
Module IMCPCReceiptCheckerFields.















Lemma successor_formula choices current owner receipt:
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices current owner=Some receipt ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt=NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_pc receipt)(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt).
Proof.
 rewrite/NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt. case At:(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner)=>[issue|];last discriminate.
 move=>[= <-]. reflexivity.
Qed.
Theorem actual_fields choices inputs initial before after records owner receipt:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false /\
 Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=low 32(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt).
Proof.
 move=>Past Link Eval Retire Receipt.
 have Origin:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial before records Past.
 have Future:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 have AfterOrigin:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial after _ Future.
 have Checker:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner.
 { rewrite(NutProof.IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link).
   exact Retire. }
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after)AfterOrigin.
 have[_[_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)Tokens _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
 rewrite Checker /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active /= in Valid.
 have Active:is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false.
 { by case Zero:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))))in Valid. }
 have[issue[At[Owner[Cycle[Code[PC Target]]]]]]:=NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices before owner receipt Receipt.
 have WB:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
 { unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire.
   case Reset:(is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Retire;last discriminate Retire.
   exact Retire. }
 have[last[_[_[Bound _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)Origin).
 have Age:Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)by rewrite WB in Bound;exact Bound.
 have AfterAt:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after owner=Some issue.
 { rewrite(NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_preserves_older_issue NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after owner Link Age). exact At. }
 have[words[Words Projection]]:=NutProof.EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after)AfterOrigin.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)words Words _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
 have Word:=Instructions owner Checker. rewrite(Projection owner)AfterAt in Word. cbn[NutProof.EXFunctionHistory.EXFunctionHistory.field_value]in Word.
 change(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 8378%num issue))in Word.
 rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(erefl true:32<=64))in Word.
 split;first exact Active. by rewrite Code.
Qed.
End IMCPCReceiptCheckerFields.
