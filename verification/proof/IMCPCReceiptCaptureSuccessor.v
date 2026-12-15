From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMCPCReceiptCaptureWord IMCPCSuccessorShapes IMCPCJointInvariantDraft BranchPCRFJointResolvedStep IMCPCReceiptCheckerFields.
Module IMCPCReceiptCaptureSuccessor.








Theorem receipt_capture_nonbru choices initial whole current entry last origins items sources owners owner receipt c:
 NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices current owner=Some receipt ->owners owner=Some(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c) ->
 low 39(Store.acc 7919%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=false ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c))=false /\
 low 39(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c))(NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment(Store.acc 51300%num(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c)))).
Proof.
 move=>Flow Receipt Source PC NonBRU.
 have Opcode:=NutProof.IMCPCReceiptCaptureWord.IMCPCReceiptCaptureWord.receipt_capture_word _ _ _ _ _ _ _ _ _ _ owner receipt _ _ Flow Receipt Source.
 split.
 - move:NonBRU. by rewrite -(NutProof.IMCPCSuccessorShapes.IMCPCSuccessorShapes.bru_low32(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)) Opcode NutProof.IMCPCSuccessorShapes.IMCPCSuccessorShapes.bru_low32.
 - have[issue[At[Owner[Cycle[Code[ReceiptPC Target]]]]]]:=NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices current owner receipt Receipt.
   have Increment:NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment(Store.acc 51300%num(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c)).
   { by rewrite -(NutProof.IMCPCSuccessorShapes.IMCPCSuccessorShapes.increment_low32(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)) Opcode NutProof.IMCPCSuccessorShapes.IMCPCSuccessorShapes.increment_low32. }
   rewrite(IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices current owner receipt Receipt)
    (NutProof.IMCPCSuccessorShapes.IMCPCSuccessorShapes.nonbru_successor _ _ _ NonBRU)(low_low _(leqnn 39))Increment ReceiptPC PC.
   apply BranchPCRFJointResolvedStep.BranchPCRFJointResolvedStep.add_low39.
   by rewrite/NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc(low_low _(leqnn 39)).
Qed.
End IMCPCReceiptCaptureSuccessor.
