From NutProof Require FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionOrdinaryIBranchResolvedSavedSuccessor IMCExceptionOrdinaryLink IMCExceptionOrdinaryPCReceiptOrdinaryBranchSelection.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCReceiptCheckerFields IMBankMemoryObservationStep ActualReferenceReset.
Module IMCExceptionOrdinaryPCExpectedOrdinaryBranchStep.

Definition classifier code:=IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code && IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch code.
Lemma branch_successor pc saved code:classifier code ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor pc saved code=low 39 saved.
Proof.
 move=>/andP[Encoding Kind]. unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor,IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.normalized_successor. rewrite Encoding.
 unfold IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode in Kind. move/eqP:Kind=>Opcode.
 unfold IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.normalized_successor,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode. by rewrite Opcode.
Qed.
(* Only actual branch source-version IH is required. The actual WB frontier
   is recovered internally from the original cursor/owner-PC ghost IH, not
   assumed as a previously completed global PC correspondence invariant. *)
Theorem actual_indexed_obligation choices inputs initial before after records expected last:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->BranchThreeViewIndexedOperands.BranchThreeViewIndexedOperands.source_relation(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation choices before after expected last classifier.
Proof.
 move=>Init Domain Past Link Eval BeforeSources.
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation.
 move=>Previous Reset owner receipt Retire Receipt Kind OwnerPC.
 have/andP[Encoding OpcodeKind]:=Kind.
 have[Valid Raw]:=IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.actual_fields choices inputs initial before after records owner receipt Past Link Eval Retire Receipt.
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 have RawBranch:IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true.
 { by rewrite Raw /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode(low_low _(erefl true:7<=32)). }
 have[n[Bound Active]]:=IMCExceptionOrdinaryPCReceiptOrdinaryBranchSelection.IMCExceptionOrdinaryPCReceiptOrdinaryBranchSelection.actual_selected choices inputs initial after _ Init (proj1 Domain) Future Valid RawBranch.
 have[issue[At[Owner[Cycle[Code[ReceiptPC Target]]]]]]:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices before owner receipt Receipt.
 have Advance:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after expected last=(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt,Some receipt).
 { by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance Reset Retire Receipt. }
 have ResetRef:is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true.
 { rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)). exact Reset. }
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
 { unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire.
   case ResetWB:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Retire;last discriminate Retire.
   exact Retire. }
 have Frontier:IMWeakPCFrontier.IMWeakPCFrontier.low_frontier(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before).
 { move=>other Slot. rewrite WB in Slot. inversion Slot;subst other.
   rewrite -ReceiptPC. exact(Logic.eq_trans OwnerPC Previous). }
 have Match:Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=low 39(Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))).
 { destruct Past as[reset_inputs first_inputs first_states view First FirstEval Prefix Trace|ex middle earlier_records Earlier First FirstEval].
   - unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire.
     cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in Retire.
     case:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Retire;discriminate Retire.
   - have Result:=IMCExceptionOrdinaryIBranchResolvedSavedSuccessor.IMCExceptionOrdinaryIBranchResolvedSavedSuccessor.actual_same_execution choices inputs initial ex middle after earlier_records n Init Domain Earlier First Link FirstEval Eval Bound BeforeSources Frontier Active.
     rewrite ResetRef in Result. exact Result. }
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match. rewrite Advance /= (IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(branch_successor _ _ _ Kind)Target(low_low _(leqnn 39)). by rewrite Match(low_low _(leqnn 39)).
Qed.
Theorem actual_obligation choices inputs initial before after records expected last:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation choices before after expected last classifier.
Proof.
 move=>Init Domain Past Link Eval Previous.
 apply(actual_indexed_obligation choices inputs initial before after records expected last Init Domain Past Link Eval).
 move=>Clear right. exact(IMBankMemoryObservationStep.IMBankMemoryObservationStep.indexed_from_bank _ _ (Previous Clear)).
Qed.
End IMCExceptionOrdinaryPCExpectedOrdinaryBranchStep.
