From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCJointInvariantDraft IMBRUNoRedirectSelectedRaw IMBRUNoRedirectSelected IMPCReceiptCheckerFields IMPCReceiptBranchSelection IMStrictLinkedCheckerWindow EXTokenHistoryValidity IMBRUNoRedirectCapturePrediction IMNoExceptionSelectedPCEXFU JALRecordedFunctionModes JALRRecordedFunctionModes EXNormalALUValid IMPCReceiptJumpSelection IMNoExceptionSelectedBranchFU BranchThreeViewFunction BranchThreeViewInstruction. 
From NutProof Require IMNonBRUEXRedirectClear IMNonBRURedirectTarget IMNoExceptionCSRRedirectClear IMRedirectReceiptSuccessor IMPCExpectedNonBRUStep IMPCActualRetirementSuccessor.
Module IMRedirectEvenReceipt.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module FU:=IMNoExceptionSelectedPCEXFU.IMNoExceptionSelectedPCEXFU.
Module I:=IMPCArithmeticCapture.IMPCArithmeticCapture.
Module Select:=IMPCReceiptJumpSelection.IMPCReceiptJumpSelection.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module Bridge:=IMBRUNoRedirectCapturePrediction.IMBRUNoRedirectCapturePrediction.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module W:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module Selected:=IMBRUNoRedirectSelectedRaw.IMBRUNoRedirectSelectedRaw.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Pred:=IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.
Module X:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module H:=EXFunctionHistory.EXFunctionHistory.
Theorem actual_nonbru choices inputs initial before records owner receipt:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)before records ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 E.is_bru(E.retired_code receipt)=false ->
 E.retired_successor receipt=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))).
Proof.
 move=>Init Domain Past Retire Receipt Redirect NonBRU.
 have WB:T.wb_token(P.tokens choices before)=Some owner.
 { unfold E.retire_owner in Retire. case Reset:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))))in Retire;last discriminate Retire. exact Retire. }
 destruct Past as[reset_inputs edgeinputs states view Init0 Eval0 Prefix0 Trace0|current before records Past First EvalMiddle];first discriminate WB.
 have Gate:is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))&&is_zero(Store.acc 8320%num(A.lane_store(P.actual choices current)))&& ~~is_zero(Store.acc 8256%num(A.lane_store(P.actual choices current)))=true.
 { have WB0:=WB. rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.wb_tokens choices initial(Prefix.samples inputs)current before First)in WB0.
   case Enabled:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))&&is_zero(Store.acc 8320%num(A.lane_store(P.actual choices current)))&& ~~is_zero(Store.acc 8256%num(A.lane_store(P.actual choices current))))in WB0 |- *;[reflexivity|discriminate WB0]. }
 have Slot:T.ex_token(P.tokens choices current)=Some owner.
 { rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.wb_tokens choices initial(Prefix.samples inputs)current before First)Gate in WB. exact WB. }
 move/andP:Gate=>[/andP[Core Flush]Consume]. move/negbTE:Consume=>Consume.
 have ExOrigin:=@O.actual_origin choices inputs initial current records Past.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)ExOrigin owner Slot.
 have ExTokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)ExOrigin.
 have[last0[_[Age _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)ExTokens.
 have Older:Nat.lt owner(P.cycle choices current)by rewrite Slot in Age;exact Age.
 have CurrentAt:P.stores choices before owner=Some issue.
 { rewrite(PF.link_preserves_older_issue Q.LoadQueue choices initial(Prefix.samples inputs)current before owner First Older). exact At. }
 have[receiptissue[ReceiptAt[_[_[Code[PC Saved]]]]]]:=E.receipt_from_owner choices before owner receipt Receipt.
 rewrite CurrentAt in ReceiptAt. inversion ReceiptAt;subst receiptissue.
 have IssueNon:E.is_bru(Store.acc 8378%num issue)=false by rewrite -Code.
 have Sources:=Bridge.actual_sources choices initial(Prefix.samples inputs)current records Past.
 have Recorded:=FrontendIMOwnerExecution.FrontendIMOwnerExecution.recorded_from_frontend choices _ initial(Prefix.samples inputs)(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)Init(D.im_domain choices initial _ Domain)ExOrigin Sources.
 have[_ ALU]:=IMNonBRUEXRedirectClear.IMNonBRUEXRedirectClear.actual_function choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)ExOrigin(P.actual choices current)owner issue(V.view_root(P.actual choices current))Slot At Recorded IssueNon.
 have CSR:=IMNoExceptionCSRRedirectClear.IMNoExceptionCSRRedirectClear.actual_clear choices inputs initial current records Init Domain Past Core.
 have[wv[WM State]]:=W.next_view choices initial(Prefix.samples inputs)current before First.
 have Target:=IMNonBRURedirectTarget.IMNonBRURedirectTarget.actual_nonbru_target choices _ _ _ _ _ _ _(P.actual choices current)wv Consume ltac:(by rewrite WM)CSR ALU.
 rewrite WM in Target.
 rewrite(IMPCReceiptCheckerFields.IMPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(IMPCExpectedNonBRUStep.IMPCExpectedNonBRUStep.nonbru_successor (E.retired_pc receipt)(E.retired_saved_target receipt)(E.retired_code receipt) ltac:(by rewrite NonBRU))PC Target.
 by rewrite(low_low _(leqnn 39)).
Qed.
Theorem actual_even choices inputs initial before records owner receipt:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)before records ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 lsb(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))))=false ->
 E.retired_successor receipt=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))).
Proof.
 move=>Init Domain Past Retire Receipt Redirect Even.
 case Bru:(E.is_bru(E.retired_code receipt));last exact(actual_nonbru choices inputs initial before records owner receipt Init Domain Past Retire Receipt Redirect Bru).
 move/orP:Bru=>[/orP[Branch|Jal]|Jalr].
 - exact(IMRedirectReceiptSuccessor.IMRedirectReceiptSuccessor.branch_raw choices before owner receipt Receipt Branch).
 - exact(IMRedirectReceiptSuccessor.IMRedirectReceiptSuccessor.jal_raw choices before owner receipt Receipt Jal).
 - have[issue[At[_[_[Code[PC Saved]]]]]]:=E.receipt_from_owner choices before owner receipt Receipt.
   rewrite(IMPCReceiptCheckerFields.IMPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)/E.normalized_successor Jalr Saved.
   exact(IMPCActualRetirementSuccessor.IMPCActualRetirementSuccessor.clear_even _ Even).
Qed.
End IMRedirectEvenReceipt.
Print Assumptions IMRedirectEvenReceipt.actual_even.
