From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorQuietStep IMCPCExpectedOrdinaryJALStep IMCPCExpectedOrdinaryJALRStep IMCPCExpectedOrdinaryBranchStep IMCPCExpectedOrdinaryNonBRUStep IMCPCExpectedCompressedControlStep IMCPCExpectedCompressedNonBRUStep WBIssueStoreOrigin.
Module IMCPCExpectedCursorActualStep.

























Lemma actual_receipt_present choices inputs initial before records owner:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->exists receipt,NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt.
Proof.
 move=>Past Retire. have History:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial before records Past.
 have WB:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
 { unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire. case Reset:(is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Retire;last discriminate Retire. exact Retire. }
 have[issue At]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)History owner WB.
 unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt. rewrite At. eexists;reflexivity.
Qed.
Lemma compressed_control code:NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru code=true ->exists op:NutProof.CControlCaptureDecode.CControlCaptureDecode.O.operation,NutProof.RVCFamilyGuards.RVCFamilyGuards.guard(NutProof.CControlCaptureDecode.CControlCaptureDecode.O.family op)code.
Proof.
 unfold NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru,NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_register_jump,NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_branch,NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_jump.
 move/orP=>[/orP[JR|JALR]|/orP[/orP[BEQZ|BNEZ]|J]].
 - exists NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CJR;exact JR.
 - exists NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CJALR;exact JALR.
 - exists NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CBEQZ;exact BEQZ.
 - exists NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ;exact BNEZ.
 - exists NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CJ;exact J.
Qed.
(* Cursor, receipt-PC and bank premises below are the previous local joint
   induction facts, never constraints on whole executions. *)
Theorem actual_from_bank choices inputs initial before after records expected last:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices before expected ->
 (forall owner receipt,NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->low 39(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_pc receipt)=low 39 expected) ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices after(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after expected last).1.
Proof.
 move=>Init Domain Past Link Eval Previous OwnerPC BeforeRF.
 case Reset:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))));last exact(NutProof.IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.actual_reset choices before after expected last Reset).
 case Retire:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before)=>[owner|];last exact(NutProof.IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.actual_bubble choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records expected last Past Link Eval Previous Reset Retire).
 have[receipt Receipt]:=actual_receipt_present choices inputs initial before records owner Past Retire.
 have Match:=OwnerPC owner receipt Retire Receipt.
 case Ordinary:(NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
 - case Branch:(NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
   + have Kind:NutProof.IMCPCExpectedOrdinaryBranchStep.IMCPCExpectedOrdinaryBranchStep.classifier(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)by rewrite/NutProof.IMCPCExpectedOrdinaryBranchStep.IMCPCExpectedOrdinaryBranchStep.classifier Ordinary Branch.
     exact(NutProof.IMCPCExpectedOrdinaryBranchStep.IMCPCExpectedOrdinaryBranchStep.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval BeforeRF Previous Reset owner receipt Retire Receipt Kind Match).
   + case Jump:(NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
     * have Kind:NutProof.IMCPCExpectedOrdinaryJALStep.IMCPCExpectedOrdinaryJALStep.classifier(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)by rewrite/NutProof.IMCPCExpectedOrdinaryJALStep.IMCPCExpectedOrdinaryJALStep.classifier Ordinary Jump.
       exact(NutProof.IMCPCExpectedOrdinaryJALStep.IMCPCExpectedOrdinaryJALStep.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval Previous Reset owner receipt Retire Receipt Kind Match).
     * case Register:(NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
       -- have Kind:NutProof.IMCPCExpectedOrdinaryJALRStep.IMCPCExpectedOrdinaryJALRStep.classifier(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)by rewrite/NutProof.IMCPCExpectedOrdinaryJALRStep.IMCPCExpectedOrdinaryJALRStep.classifier Ordinary Register.
          exact(NutProof.IMCPCExpectedOrdinaryJALRStep.IMCPCExpectedOrdinaryJALRStep.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval BeforeRF Previous Reset owner receipt Retire Receipt Kind Match).
       -- have Kind:NutProof.IMCPCExpectedOrdinaryNonBRUStep.IMCPCExpectedOrdinaryNonBRUStep.classifier(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)by rewrite/NutProof.IMCPCExpectedOrdinaryNonBRUStep.IMCPCExpectedOrdinaryNonBRUStep.classifier Ordinary/NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru Branch Jump Register.
          exact(NutProof.IMCPCExpectedOrdinaryNonBRUStep.IMCPCExpectedOrdinaryNonBRUStep.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval Previous Reset owner receipt Retire Receipt Kind Match).
 - case Control:(NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)).
   + have[op Kind]:=compressed_control _ Control.
     exact(NutProof.IMCPCExpectedCompressedControlStep.IMCPCExpectedCompressedControlStep.actual_obligations choices inputs initial before after records expected last Init Domain Past Link Eval BeforeRF op Previous Reset owner receipt Retire Receipt Kind Match).
   + have Kind:NutProof.IMCPCExpectedCompressedNonBRUStep.IMCPCExpectedCompressedNonBRUStep.classifier(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)by rewrite/NutProof.IMCPCExpectedCompressedNonBRUStep.IMCPCExpectedCompressedNonBRUStep.classifier Ordinary Control.
     exact(NutProof.IMCPCExpectedCompressedNonBRUStep.IMCPCExpectedCompressedNonBRUStep.actual_obligation choices inputs initial before after records expected last Init Domain Past Link Eval Previous Reset owner receipt Retire Receipt Kind Match).
Qed.
End IMCPCExpectedCursorActualStep.
