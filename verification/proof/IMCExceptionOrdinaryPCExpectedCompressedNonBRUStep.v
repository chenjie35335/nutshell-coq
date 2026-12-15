From NutProof Require FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionOrdinaryLink IMCExceptionReferenceSafe.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceCompressedNonBRUNext RVCGuardLow32 IMCPCReceiptCheckerFields IMReferenceNonBRUNext ReferenceSLLWGuardExclusion ReferenceMemoryInstructionView BranchPCRFJointResolvedStep IMWeakPCFrontier IMStrictLinkedCheckerWindow ActualReferenceReset.
Module IMCExceptionOrdinaryPCExpectedCompressedNonBRUStep.

Definition classifier code:= ~~IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code && ~~IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru code.
Lemma c_bru_low32 code:IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru(low 32 code)=IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru code.
Proof. unfold IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru,IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_register_jump,IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_branch,IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_jump. by rewrite !RVCGuardLow32.RVCGuardLow32.guard_low32. Qed.
Lemma nonbru_successor pc saved code:classifier code ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor pc saved code=low 39(LoFirrtl.addB_ext(low 39 pc)(from_nat 3 2)).
Proof. move=>/andP[Compressed NonBRU]. exact(IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.compressed_nonbru pc saved code Compressed(negbTE NonBRU)). Qed.
(* expected/reference_match and owner-PC matching below are exactly the
   internal ghost induction goals already declared in Ledger. No new scope. *)
Theorem actual_obligation choices inputs initial before after records expected last:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation choices before after expected last classifier.
Proof.
 move=>Init Domain Past Link Eval.
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.opcode_obligation.
 move=>Previous Reset owner receipt Retire Receipt NonBRU OwnerPC.
 have[Valid Raw]:=IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.actual_fields choices inputs initial before after records owner receipt Past Link Eval Retire Receipt.
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 have Reached:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after _ Future.
 have Unblocked:=IMCExceptionReferenceSafe.IMCExceptionReferenceSafe.reached_unblocked choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))Init (proj1 Domain) Reached.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after).
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))in Decode.
 rewrite Valid Unblocked in Decode.
 have /andP[Compressed NotControl]:=NonBRU.
 have Encoding:low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))!=ones 2.
 { rewrite Decode Raw(low_low _ (erefl true:2<=32)). exact Compressed. }
 have NoControl:IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false.
 { rewrite Decode Raw c_bru_low32. exact(negbTE NotControl). }
 have Clear:=proj2 (proj2 Domain).
 have Next:=ReferenceCompressedNonBRUNext.ReferenceCompressedNonBRUNext.actual_next(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)Encoding NoControl Valid Clear.
 have Advance:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after expected last=(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt,Some receipt).
 { by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance Reset Retire Receipt. }
 have ResetRef:is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true.
 { rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)). exact Reset. }
 have[rv[Store State]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Carry:=IMWeakPCFrontier.IMWeakPCFrontier.reference_carry choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)rv.
 have Cursor:low 39 expected=low 39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))).
 { rewrite -Store Carry(low_low _(erefl true:39<=64)). exact Previous. }
 have Aligned:low 39(low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_pc receipt))=low 39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))).
 { by rewrite(low_low _(leqnn 39))OwnerPC Cursor. }
 rewrite ResetRef in Next.
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match. rewrite Advance /= (IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)(nonbru_successor _ _ _ NonBRU)(low_low _(leqnn 39))Next(low_low _(erefl true:39<=64)).
 exact(BranchPCRFJointResolvedStep.BranchPCRFJointResolvedStep.add_low39 _ _ _ Aligned).
Qed.
End IMCExceptionOrdinaryPCExpectedCompressedNonBRUStep.
