From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMPCArithmeticCapture ReferenceAUIPCInstructionFields ReferenceJALInstructionFields ReferenceJALRInstructionFields ReferenceAUIPCDestination ReferenceJALDestination ReferenceJALRDestination ReferenceRFStandardSourceLeaves.
Module IMPCReferenceWriteFields.



Theorem selected_fields {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(NutProof.IMPCArithmeticCapture.IMPCArithmeticCapture.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 extract 1 0(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] /\
 Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct op;move=>Selected.
 - have[Valid[_ Decode]]:=ReferenceAUIPCInstructionFields.ReferenceAUIPCInstructionFields.active_instruction view Selected.
   have Low:=ReferenceAUIPCInstructionFields.ReferenceAUIPCInstructionFields.low_bits view Selected.
   rewrite Decode(low_low _ (erefl true:2<=32))in Low.
   split;first exact Valid. split;last exact(ReferenceAUIPCDestination.ReferenceAUIPCDestination.actual_field view Selected).
   by rewrite ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 - have[Valid[_ Decode]]:=ReferenceJALInstructionFields.ReferenceJALInstructionFields.active_instruction view Selected.
   have Low:=ReferenceJALInstructionFields.ReferenceJALInstructionFields.low_bits view Selected.
   rewrite Decode(low_low _ (erefl true:2<=32))in Low.
   split;first exact Valid. split;last exact(ReferenceJALDestination.ReferenceJALDestination.actual_field view Selected).
   by rewrite ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 - have[Valid[_ Decode]]:=ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.active_instruction view Selected.
   have Low:=ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.low_bits view Selected.
   rewrite Decode(low_low _ (erefl true:2<=32))in Low.
   split;first exact Valid. split;last exact(ReferenceJALRDestination.ReferenceJALRDestination.actual_field view Selected).
   by rewrite ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
Qed.
End IMPCReferenceWriteFields.
