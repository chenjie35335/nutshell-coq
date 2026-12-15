From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCReceiptCheckerFields IMCPCSuccessorShapes WBIssueStoreOrigin FetchRedirectLiveWBOwner PipelineResetCoherence.
Module IMCRedirectActualReceipt.










Lemma actual_receipt_present choices inputs initial before records owner:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->exists receipt,IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt.
Proof.
 move=>Past Retire. have History:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial before records Past.
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
 { unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire. case Reset:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Retire;last discriminate Retire. exact Retire. }
 have[issue At]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)History owner WB.
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt. rewrite At. eexists;reflexivity.
Qed.
(* This is the same current WB and recorded issue store, not an independently
   chosen receipt. Raw target remains raw, including its low bit. *)
Theorem actual_receipt choices inputs initial before records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 exists owner receipt,
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner /\
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt /\
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_owner receipt=owner /\IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_cycle receipt= EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before /\
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt=Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) /\
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt=false::behead(low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))) /\
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=false ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)||IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))).
Proof.
 move=>Past Clear Redirect.
 have Origin:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial before records Past.
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)Origin.
 have[_[Valid _]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)Tokens _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
 have Active:=FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.actual_redirect_valid(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Redirect.
 have[owner WB]:exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
 { case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before))=>[owner|];first by exists owner.
   rewrite Slot Active in Valid. discriminate Valid. }
 have WBReset:is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
   by rewrite Same. }
 have Retire:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner WBReset.
 have[receipt Receipt]:=actual_receipt_present choices inputs initial before records owner Past Retire.
 have[issue[At[Owner[Cycle[Code[PC Target]]]]]]:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices before owner receipt Receipt.
 exists owner,receipt. split;first exact Retire. split;first exact Receipt.
 split;first exact Owner. split;first exact Cycle. split;first exact Target. split.
 - move=>Kind. by rewrite(IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(IMCPCSuccessorShapes.IMCPCSuccessorShapes.jalr_successor _ _ _ Kind) Target.
 - move=>NotJALR /orP[Branch|Jal].
   + by rewrite(IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(IMCPCSuccessorShapes.IMCPCSuccessorShapes.branch_successor _ _ _ Branch)Target.
   + by rewrite(IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(IMCPCSuccessorShapes.IMCPCSuccessorShapes.jal_successor _ _ _ Jal)Target.
Qed.
End IMCRedirectActualReceipt.
