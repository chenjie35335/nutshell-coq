From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CompressedMemoryAddressFromRecordedPacket ReferenceCompressedMemoryVirtualAddress
 IMCPCExpectedCursorQuietStep DUTPMPIMCLegalStrictRun DUTLSUIMCLegalIdleStrictRun.
From NutProof Require IMCExceptionDUTOnly IMCExceptionSystemCompressedBase IMCExceptionFaultAddressIssue.
From NutProof Require IMCExceptionDUTOnlyAligned.
Module IMCExceptionSystemCompressedRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.
Import ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionDUTOnly.IMCExceptionDUTOnly.
Import IMCExceptionAccessSite.IMCExceptionAccessSite.
Import IMCExceptionSystemCompressedBase.IMCExceptionSystemCompressedBase.
Import IMCExceptionFaultAddressIssue.IMCExceptionFaultAddressIssue.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc LoFormalCircuit.LoFormalCircuit.eval_module.

(* The library's address theorem is polymorphic in its projection
   carrier. Only the stored 103 bus is inspected. This record is never
   asserted to occur in the history, a queue or a report. *)
Definition carrier {choices} (ex:point choices) op :=
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.Capture
   (cycle choices ex) (is_store op) (wires ex)
   (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token (tokens choices ex)).
Local Notation address_of := DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address.

Lemma projection {choices} (ex:point choices) op :
 address_of (carrier ex op)=low 39 (Store.acc 43615%num (wires ex)).
Proof.
 change (LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc 103%num (wires ex))=low 39 (Store.acc 43615%num (wires ex))).
 unfold wires.
 rewrite -(IMCExceptionFaultAddressWire.IMCExceptionFaultAddressWire.address_bus (actual choices ex))
    fit_uint_low (low_low _ (leqnn 39)). reflexivity.
Qed.

Lemma bus_virtual choices initial whole (ex before after:point choices) events owner issue op :
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
   1 [::lo_module_0] 0%num [::] (states choices before) (inputs choices after) false=Some (states choices after) ->
 ledger_history choices (cycle choices before) (states choices before) (tokens choices before) (stores choices before) events ->
 (is_zero (Store.acc 1297%num (wires before))=true ->
    RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation (view_state (actual choices before))) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=Some owner ->
 stores choices after owner=Some issue -> Store.acc 8337%num issue=from_nat 3 1 ->
 is_zero (Store.acc (guard op) (wires after))=false ->
 low 39 (Store.acc 43615%num (wires ex))=operands issue ->
 low 39 (Store.acc 44957%num (wires ex))=low 39 (Store.acc (virtual_leaf op) (wires after)).
Proof.
 move=> Link. destruct Link as [k older i0 s0 i1 s1 tok ss entry labels cache query output b a Exec Prefix Trace].
 move=> Eval Ledger Bank Slot At FU Active Bus.
 have Input:address_of (carrier ex op)=LoCircuit.LoCircuit.fit (Fuint 39)
   (LoFirrtl.addB_ext (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 8326%num issue))
                      (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 8323%num issue))).
 { by rewrite projection Bus /operands !fit_uint_low. }
 have Sum:=CompressedMemoryAddressFromRecordedPacket.CompressedMemoryAddressFromRecordedPacket.actual_captured_address
   choices k older i0 s0 i1 s1 tok ss events b a owner issue (carrier ex op) op
   Ledger Eval Slot Active Bank At FU Input.
 have Virtual:=captured_to_virtual a op (address_of (carrier ex op)) Sum.
 rewrite projection fit_uint_low /wires (IMCExceptionFaultAddressWire.IMCExceptionFaultAddressWire.full (actual choices ex))
   (low_low _ (erefl true:39<=64)) in Virtual. exact Virtual.
Qed.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation step := (edge choices samples initial).

Theorem compressed_base ex before after records :
 run ex records -> step ex before -> step before after ->
 invariant choices initial whole before -> is_zero (Store.acc 9772%num (wires after))=false ->
 Store.acc 7967%num (wires ex)=from_nat 3 1 -> compressed_misalignment (wires ex) (wires after) ->
 reference_misalignment (wires after).
Proof.
 move=> Run [L0 E0] [L1 E1] [state [events [WB _]]] Valid FU [op [_ [Family [Active [_ Mis]]]]].
 have Past:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past L1 E1.
 have [owner Slot]:exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=Some owner.
 { case Token:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after))=>[owner|];first by exists owner.
   have Empty:=IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.checker_empty_valid_zero
     choices initial whole after _ Check Token.
   unfold wires in Valid. by rewrite Valid in Empty. }
 have [earlier Ledger]:=DUTPMPIMCLegalStrictRun.DUTPMPIMCLegalStrictRun.strict_ledger choices initial whole ex records Run.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices (cycle choices ex)
    (states choices ex) (tokens choices ex) (stores choices ex) earlier Ledger.
 have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle
    choices reset_sample initial whole Init Legal ex records Run.
 have [issue [At [Issued Bus]]]:=from_issue choices initial whole ex before after owner L0 L1 Origin Slot Idle FU.
 have Virtual:=bus_virtual choices initial whole ex before after events owner issue op L1 E1 WB
   (IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.bank _ _ _ _ state) Slot At Issued Active Bus.
 have Width:width_code (corresponding op)=count op by destruct op.
 have Bound:count op<=39 by destruct op.
 have Low:=f_equal (low (count op)) Virtual.
 rewrite !(low_low _ Bound) in Low.
 apply (misaligned (actual choices after) op Family Active).
 change (low (width_code (corresponding op)) (Store.acc 44957%num (wires ex))<>zeros (width_code (corresponding op))) in Mis.
 rewrite Width Low in Mis. exact Mis.
Qed.

Theorem cases ex before after records :
 run ex records -> step ex before -> step before after ->
 invariant choices initial whole before -> wb_event before=true ->
 is_zero (Store.acc 9772%num (wires after))=false ->
 is_zero (Store.acc 14810%num (wires after))=true ->
 access_site ex \/ reference_misalignment (wires after).
Proof.
 move=> Run Step0 Step1 Prior WB Valid Quiet.
 have [Site|[FU Mis]]:=IMCExceptionDUTOnlyAligned.IMCExceptionDUTOnlyAligned.cases_with_fu
   choices samples initial Init Legal Startup ex before after records Run Step0 Step1 Prior WB Valid Quiet.
 - by left.
 - right. exact (compressed_base ex before after records Run Step0 Step1 Prior Valid FU Mis).
Qed.
End Run.
Print Assumptions projection.
Print Assumptions bus_virtual.
Print Assumptions cases.
End IMCExceptionSystemCompressedRun.
