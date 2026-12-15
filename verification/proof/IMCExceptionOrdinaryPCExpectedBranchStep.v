From NutProof Require FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionOrdinaryCBranchSavedSuccessor IMCExceptionOrdinaryLink IMCExceptionOrdinaryPCReceiptCSelection.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCCompressedBranchShape IMCPCReceiptCheckerFields IMBankMemoryObservationStep ActualReferenceReset.
Module IMCExceptionOrdinaryPCExpectedBranchStep.

(* The preceding RF relation is a local joint-induction premise. The cursor
   and receipt owner recover the WB PC frontier internally. *)
Theorem actual_obligation choices inputs initial before after records expected last op:
 CBranchSourceFields.CBranchSourceFields.branch_op op ->LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation choices before after expected last (RVCFamilyGuards.RVCFamilyGuards.guard(CControlCaptureDecode.CControlCaptureDecode.O.family op)).
Proof.
 move=>Cases Init Domain Past Link Eval PreviousRF.
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation.
 move=>Previous Reset owner receipt Retire Receipt Kind OwnerPC.
 have[Valid Raw]:=IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.actual_fields choices inputs initial before after records owner receipt Past Link Eval Retire Receipt.
 have Member:List.In(CControlCaptureDecode.CControlCaptureDecode.O.family op)ReferenceFrontendCControlGuards.ReferenceFrontendCControlGuards.families.
 { destruct Cases as[Case|Case];subst op;cbn[CControlCaptureDecode.CControlCaptureDecode.O.family ReferenceFrontendCControlGuards.ReferenceFrontendCControlGuards.families List.In];tauto. }
 have Active:=IMCExceptionOrdinaryPCReceiptCSelection.IMCExceptionOrdinaryPCReceiptCSelection.actual_receipt_family choices inputs initial before after records owner receipt(CControlCaptureDecode.CControlCaptureDecode.O.family op)Init (proj1 Domain) Past Link Eval Retire Receipt Member Kind.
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
   - have Result:=IMCExceptionOrdinaryCBranchSavedSuccessor.IMCExceptionOrdinaryCBranchSavedSuccessor.actual_same_execution choices inputs initial ex middle after earlier_records op Cases Init Domain Earlier First Link FirstEval Eval PreviousRF Frontier Active.
     rewrite ResetRef in Result. exact Result. }
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match. rewrite Advance /= (IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(IMCPCCompressedBranchShape.IMCPCCompressedBranchShape.branch_successor (CControlCaptureDecode.CControlCaptureDecode.O.family op) _ _ _ ltac:(destruct Cases as[Case|Case];subst op;[left|right];reflexivity) Kind)Target(low_low _(leqnn 39)). by rewrite Match(low_low _(leqnn 39)).
Qed.
End IMCExceptionOrdinaryPCExpectedBranchStep.
