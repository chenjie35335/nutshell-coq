From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMNoExceptionSelectedArithmeticWB IMStrictCheckerOwnerWindow EXTokenHistoryValidity EXWBCheckerOrderedHistory EXFunctionHistoryRaw EXFunctionJointHistory MscratchInstructionFields.
Module IMPCReceiptCheckerFields.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module W:=IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module X:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma successor_formula choices current owner receipt:
 E.actual_receipt choices current owner=Some receipt ->
 E.retired_successor receipt=E.normalized_successor(E.retired_pc receipt)(E.retired_saved_target receipt)(E.retired_code receipt).
Proof.
 rewrite/E.actual_receipt. case At:(P.stores choices current owner)=>[issue|];last discriminate.
 move=>[= <-]. reflexivity.
Qed.
Theorem actual_fields choices inputs initial before after records owner receipt:
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 is_zero(Store.acc 9772%num(A.lane_store(P.actual choices after)))=false /\
 Store.acc 9773%num(A.lane_store(P.actual choices after))=low 32(E.retired_code receipt).
Proof.
 move=>Past Link Eval Retire Receipt.
 have Origin:=@O.actual_origin choices inputs initial before records Past.
 have Future:=S.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 have AfterOrigin:=@O.actual_origin choices inputs initial after _ Future.
 have Checker:T.checker_token(P.tokens choices after)=Some owner.
 { rewrite(W.checker_tokens choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link).
   exact Retire. }
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(P.cycle choices after)(P.states choices after)(P.tokens choices after)(P.stores choices after)AfterOrigin.
 have[_[_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(P.cycle choices after)(P.states choices after)(P.tokens choices after)Tokens _ (V.view_root(P.actual choices after)).
 rewrite Checker /T.active /= in Valid.
 have Active:is_zero(Store.acc 9772%num(A.lane_store(P.actual choices after)))=false.
 { by case Zero:(is_zero(Store.acc 9772%num(A.lane_store(P.actual choices after))))in Valid. }
 have[issue[At[Owner[Cycle[Code[PC Target]]]]]]:=E.receipt_from_owner choices before owner receipt Receipt.
 have WB:T.wb_token(P.tokens choices before)=Some owner.
 { unfold E.retire_owner in Retire.
   case Reset:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))))in Retire;last discriminate Retire.
   exact Retire. }
 have[last[_[_[Bound _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)Origin).
 have Age:Nat.lt owner(P.cycle choices before)by rewrite WB in Bound;exact Bound.
 have AfterAt:P.stores choices after owner=Some issue.
 { rewrite(PF.link_preserves_older_issue Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after owner Link Age). exact At. }
 have[words[Words Projection]]:=H.history_instruction_projection choices(P.cycle choices after)(P.states choices after)(P.tokens choices after)(P.stores choices after)AfterOrigin.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices(P.cycle choices after)(P.states choices after)(P.tokens choices after)words Words _ (V.view_root(P.actual choices after)).
 have Word:=Instructions owner Checker. rewrite(Projection owner)AfterAt in Word. cbn[H.field_value]in Word.
 change(Store.acc 9773%num(A.lane_store(P.actual choices after))=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 8378%num issue))in Word.
 rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low X.fit_uint_low(low_low _(erefl true:32<=64))in Word.
 split;first exact Active. by rewrite Code.
Qed.
Print Assumptions actual_fields.
End IMPCReceiptCheckerFields.
