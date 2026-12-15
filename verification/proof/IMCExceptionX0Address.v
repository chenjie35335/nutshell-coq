From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFIssueZeroOperands ReferenceRFIndexedRead ReferenceX0DirectHistory
 RFSelectedRegisterReadAgreement ReferenceMemoryLoadLeftIndex ReferenceMemoryStoreLeftIndex.
From NutProof Require IMCExceptionX0Immediate IMCExceptionFaultAddressRF IMCExceptionReferenceFaultPattern.

Module IMCExceptionX0Address.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionFaultAddressRF.IMCExceptionFaultAddressRF.
Import IMCExceptionFaultAddressIssue.IMCExceptionFaultAddressIssue.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionX0Immediate.IMCExceptionX0Immediate.
Local Opaque TE.vtyp Store.acc.

(* Only the encoded rs1 field and displacement matter here. Neither the
   pre-trap register comparison nor a checker-to-issue equality is assumed. *)
Definition x0 (word:bits) := extract 19 15 (low 32 word)=zeros 5.

Section Checker.
Context {choices k older inputs st}
 (v:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older inputs st)
 (tok:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens) (ss:nat->option Store.t).
Local Notation r := (lane_store v).
Local Notation word := (Store.acc 9773%num r).
Hypothesis Origin:EXFunctionHistory.EXFunctionHistory.origin_history choices k st tok ss.

Lemma read_zero :
 Store.acc 21679%num r=zeros 5 -> Store.acc 20102%num r=zeros 64.
Proof.
 move=>Index.
 have Read:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read
    RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port
    v RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_member.
 cbn zeta in Read.
 rewrite RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_source
    RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_root Index in Read.
 change(Store.acc 20102%num r=LoCircuit.LoCircuit.fit (Fuint 64)(Store.acc 9763%num r))in Read.
 rewrite Read (ReferenceX0DirectHistory.ReferenceX0DirectHistory.actual_view_zero
     choices k st tok ss older inputs v Origin). reflexivity.
Qed.

Theorem checker_address owner issue i :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tok=Some owner ->
 ss owner=Some issue -> Store.acc 8337%num issue=from_nat 3 1 ->
 is_zero(Store.acc (key i) r)=false -> memory i -> x0 word ->
 IMCExceptionFaultAddressIssue.IMCExceptionFaultAddressIssue.operands issue=low 39(effective r) /\ effective r=displacement i (low 32 word).
Proof.
 move=>Slot At FU Active Mem Zero.
 have [Valid [_ Decode]]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw v i Active.
 have Match:=IMCExceptionReferenceFaultPattern.IMCExceptionReferenceFaultPattern.selected v i Valid Active.
 have [Pat Imm]:memory_pattern r /\ Store.acc 23896%num r=displacement i (low 32 word).
 { rewrite -Decode. destruct i;cbn [memory] in Mem;try contradiction;
   first [exact(conj (or_introl Match) (proj2 Match)) | exact(conj (or_intror Match) (proj2 Match))]. }
 have Index:Store.acc 21679%num r=zeros 5.
 { destruct Pat as [[Load _]|[Write _]].
   - rewrite (ReferenceMemoryLoadLeftIndex.ReferenceMemoryLoadLeftIndex.actual_load_left_source v Load Valid) Decode.
     exact Zero.
   - rewrite (ReferenceMemoryStoreLeftIndex.ReferenceMemoryStoreLeftIndex.actual_store_left_source v Write Valid) Decode.
     exact Zero. }
 have [Kind [Port Immediate]]:=operands_at_checker v tok ss owner issue Origin Slot At FU Valid Decode Pat.
 have Source:EXIssueOperandSelection.EXIssueOperandSelection.source_index false issue=0.
 { change(to_nat(Store.acc 8099%num issue)=0). rewrite -Port Index. reflexivity. }
 have Base:Store.acc 8326%num issue=zeros 64:=
    RFIssueZeroOperands.RFIssueZeroOperands.recorded_zero choices k st tok ss Origin owner issue false At Source Kind.
 have Ref:=read_zero Index.
 split;last exact(address r i (low 32 word) Ref Imm).
 by rewrite /IMCExceptionFaultAddressIssue.IMCExceptionFaultAddressIssue.operands /effective Base Ref Immediate (low_low _ (erefl true:39<=64)).
Qed.
End Checker.
End IMCExceptionX0Address.
