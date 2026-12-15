From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCReceiptCheckerFields IMCPCReceiptOrdinaryBranchSelection IMCIBranchResolvedSavedSuccessor IMBankMemoryObservationStep ActualReferenceReset.
Module IMCPCExpectedOrdinaryBranchStep.


















Definition classifier code:=NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code && NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch code.
Lemma branch_successor pc saved code:classifier code ->NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor pc saved code=low 39 saved.
Proof.
 move=>/andP[Encoding Kind]. unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor,NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.normalized_successor. rewrite Encoding.
 unfold NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode in Kind. move/eqP:Kind=>Opcode.
 unfold NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.normalized_successor,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode. by rewrite Opcode.
Qed.
(* Only actual branch source-version IH is required. The actual WB frontier
   is recovered internally from the original cursor/owner-PC ghost IH, not
   assumed as a previously completed global PC correspondence invariant. *)
Theorem actual_indexed_obligation choices inputs initial before after records expected last:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->NutProof.BranchThreeViewIndexedOperands.BranchThreeViewIndexedOperands.source_relation(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation choices before after expected last classifier.
Proof.
 move=>Init Domain Past Link Eval BeforeSources.
 unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation.
 move=>Previous Reset owner receipt Retire Receipt Kind OwnerPC.
 have/andP[Encoding OpcodeKind]:=Kind.
 have[Valid Raw]:=NutProof.IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.actual_fields choices inputs initial before after records owner receipt Past Link Eval Retire Receipt.
 have Future:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 have RawBranch:NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true.
 { by rewrite Raw /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode(low_low _(erefl true:7<=32)). }
 have[n[Bound Active]]:=IMCPCReceiptOrdinaryBranchSelection.IMCPCReceiptOrdinaryBranchSelection.actual_selected choices inputs initial after _ Init Domain Future Valid RawBranch.
 have[issue[At[Owner[Cycle[Code[ReceiptPC Target]]]]]]:=NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices before owner receipt Receipt.
 have Advance:NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after expected last=(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt,Some receipt).
 { by rewrite/NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance Reset Retire Receipt. }
 have ResetRef:is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true.
 { rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)). exact Reset. }
 have WB:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
 { unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire.
   case ResetWB:(is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Retire;last discriminate Retire.
   exact Retire. }
 have Frontier:NutProof.IMWeakPCFrontier.IMWeakPCFrontier.low_frontier(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before).
 { move=>other Slot. rewrite WB in Slot. inversion Slot;subst other.
   rewrite -ReceiptPC. exact(Logic.eq_trans OwnerPC Previous). }
 have Match:Store.acc 46586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=low 39(Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))).
 { destruct Past as[reset_inputs first_inputs first_states view First FirstEval Prefix Trace|ex middle earlier_records Earlier First FirstEval].
   - unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire.
     cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in Retire.
     case:(is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Retire;discriminate Retire.
   - have Result:=IMCIBranchResolvedSavedSuccessor.IMCIBranchResolvedSavedSuccessor.actual_same_execution choices inputs initial ex middle after earlier_records n Init Domain Earlier First Link FirstEval Eval Bound BeforeSources Frontier Active.
     rewrite ResetRef in Result. exact Result. }
 unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match. rewrite Advance /= (NutProof.IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(branch_successor _ _ _ Kind)Target(low_low _(leqnn 39)). by rewrite Match(low_low _(leqnn 39)).
Qed.
Theorem actual_obligation choices inputs initial before after records expected last:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation choices before after expected last classifier.
Proof.
 move=>Init Domain Past Link Eval Previous.
 apply(actual_indexed_obligation choices inputs initial before after records expected last Init Domain Past Link Eval).
 move=>Clear right. exact(NutProof.IMBankMemoryObservationStep.IMBankMemoryObservationStep.indexed_from_bank _ _ (Previous Clear)).
Qed.
End IMCPCExpectedOrdinaryBranchStep.
