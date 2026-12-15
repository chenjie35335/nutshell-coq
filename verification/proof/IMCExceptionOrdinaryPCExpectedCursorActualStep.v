From NutProof Require FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionOrdinaryLink IMCExceptionOrdinaryPCExpectedCompressedControlStep IMCExceptionOrdinaryPCExpectedCompressedNonBRUStep IMCExceptionOrdinaryPCExpectedOrdinaryBranchStep IMCExceptionOrdinaryPCExpectedOrdinaryJALRStep IMCExceptionOrdinaryPCExpectedOrdinaryJALStep IMCExceptionOrdinaryPCExpectedOrdinaryNonBRUStep.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorQuietStep WBIssueStoreOrigin.
Module IMCExceptionOrdinaryPCExpectedCursorActualStep.

Lemma actual_receipt_present choices inputs initial before records owner:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->exists receipt,IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt.
Proof.
 move=>Past Retire. have History:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial before records Past.
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
 { unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire. case Reset:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Retire;last discriminate Retire. exact Retire. }
 have[issue At]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)History owner WB.
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt. rewrite At. eexists;reflexivity.
Qed.
Lemma compressed_control code:IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru code=true ->exists op:CControlCaptureDecode.CControlCaptureDecode.O.operation,RVCFamilyGuards.RVCFamilyGuards.guard(CControlCaptureDecode.CControlCaptureDecode.O.family op)code.
Proof.
 unfold IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru,IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_register_jump,IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_branch,IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_jump.
 move/orP=>[/orP[JR|JALR]|/orP[/orP[BEQZ|BNEZ]|J]].
 - exists CControlCaptureDecode.CControlCaptureDecode.O.CJR;exact JR.
 - exists CControlCaptureDecode.CControlCaptureDecode.O.CJALR;exact JALR.
 - exists CControlCaptureDecode.CControlCaptureDecode.O.CBEQZ;exact BEQZ.
 - exists CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ;exact BNEZ.
 - exists CControlCaptureDecode.CControlCaptureDecode.O.CJ;exact J.
Qed.
(* Cursor, receipt-PC and bank premises below are the previous local joint
   induction facts, never constraints on whole executions. *)
Theorem actual_from_bank choices inputs initial before after records expected last:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices before expected ->
 (forall owner receipt,IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_pc receipt)=low 39 expected) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices after(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after expected last).1.
Proof.
 move=>Init Domain Past Link Eval Previous OwnerPC BeforeRF.
 case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))));last exact(IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.actual_reset choices before after expected last Reset).
 case Retire:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before)=>[owner|];last exact(IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.actual_bubble choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records expected last Past Link Eval Previous Reset Retire).
 have[receipt Receipt]:=actual_receipt_present choices inputs initial before records owner Past Retire.
 have Match:=OwnerPC owner receipt Retire Receipt.
 case Ordinary:(IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
 - case Branch:(IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
   + have Kind:IMCExceptionOrdinaryPCExpectedOrdinaryBranchStep.IMCExceptionOrdinaryPCExpectedOrdinaryBranchStep.classifier(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)by rewrite/IMCExceptionOrdinaryPCExpectedOrdinaryBranchStep.IMCExceptionOrdinaryPCExpectedOrdinaryBranchStep.classifier Ordinary Branch.
     exact(IMCExceptionOrdinaryPCExpectedOrdinaryBranchStep.IMCExceptionOrdinaryPCExpectedOrdinaryBranchStep.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval BeforeRF Previous Reset owner receipt Retire Receipt Kind Match).
   + case Jump:(IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
     * have Kind:IMCExceptionOrdinaryPCExpectedOrdinaryJALStep.IMCExceptionOrdinaryPCExpectedOrdinaryJALStep.classifier(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)by rewrite/IMCExceptionOrdinaryPCExpectedOrdinaryJALStep.IMCExceptionOrdinaryPCExpectedOrdinaryJALStep.classifier Ordinary Jump.
       exact(IMCExceptionOrdinaryPCExpectedOrdinaryJALStep.IMCExceptionOrdinaryPCExpectedOrdinaryJALStep.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval Previous Reset owner receipt Retire Receipt Kind Match).
     * case Register:(IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
       -- have Kind:IMCExceptionOrdinaryPCExpectedOrdinaryJALRStep.IMCExceptionOrdinaryPCExpectedOrdinaryJALRStep.classifier(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)by rewrite/IMCExceptionOrdinaryPCExpectedOrdinaryJALRStep.IMCExceptionOrdinaryPCExpectedOrdinaryJALRStep.classifier Ordinary Register.
          exact(IMCExceptionOrdinaryPCExpectedOrdinaryJALRStep.IMCExceptionOrdinaryPCExpectedOrdinaryJALRStep.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval BeforeRF Previous Reset owner receipt Retire Receipt Kind Match).
       -- have Kind:IMCExceptionOrdinaryPCExpectedOrdinaryNonBRUStep.IMCExceptionOrdinaryPCExpectedOrdinaryNonBRUStep.classifier(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)by rewrite/IMCExceptionOrdinaryPCExpectedOrdinaryNonBRUStep.IMCExceptionOrdinaryPCExpectedOrdinaryNonBRUStep.classifier Ordinary/IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru Branch Jump Register.
          exact(IMCExceptionOrdinaryPCExpectedOrdinaryNonBRUStep.IMCExceptionOrdinaryPCExpectedOrdinaryNonBRUStep.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval Previous Reset owner receipt Retire Receipt Kind Match).
 - case Control:(IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
   + have[op Kind]:=compressed_control _ Control.
     exact(IMCExceptionOrdinaryPCExpectedCompressedControlStep.IMCExceptionOrdinaryPCExpectedCompressedControlStep.actual_obligations choices inputs initial before after records expected last Init Domain Past Link Eval BeforeRF op Previous Reset owner receipt Retire Receipt Kind Match).
   + have Kind:IMCExceptionOrdinaryPCExpectedCompressedNonBRUStep.IMCExceptionOrdinaryPCExpectedCompressedNonBRUStep.classifier(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)by rewrite/IMCExceptionOrdinaryPCExpectedCompressedNonBRUStep.IMCExceptionOrdinaryPCExpectedCompressedNonBRUStep.classifier Ordinary Control.
     exact(IMCExceptionOrdinaryPCExpectedCompressedNonBRUStep.IMCExceptionOrdinaryPCExpectedCompressedNonBRUStep.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval Previous Reset owner receipt Retire Receipt Kind Match).
Qed.
End IMCExceptionOrdinaryPCExpectedCursorActualStep.
