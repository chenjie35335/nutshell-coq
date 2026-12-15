From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionFaultAddressRF IMCExceptionReferenceFaultPattern
 IMCExceptionWinnerPayload IMCExceptionOwnerDecision IMCExceptionCursorLedger.
Module IMCExceptionFaultAddressPair.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionWinningCause.IMCExceptionWinningCause.
Import IMCExceptionWinnerRows.IMCExceptionWinnerRows.
Import IMCExceptionWinnerPayload.IMCExceptionWinnerPayload.
Import IMCExceptionWriteback.IMCExceptionWriteback.
Import IMCExceptionFaultAddressRF.IMCExceptionFaultAddressRF.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.
Local Notation canonical := MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical.

(* The observation guard of an ordinary memory request is disabled on
   misalignment. The precise unresolved format question concerns only
   the upper 25 bits of the reference effective address at that event. *)
Definition address_format (s:Store.t) (f:fault):Prop :=
 match f with
 | load_misaligned | store_misaligned => canonical (effective s)
 | _ => True
 end.

Lemma fu_from_misaligned {choices k prior inputs states}
 (ex:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) prior inputs states) :
 fault_owner(lane_store ex) ->
 Store.acc 44938%num(lane_store ex)=zeros 3 ->
 Store.acc 41573%num(lane_store ex)=[::Store.acc 7967%num(lane_store ex)==from_nat 3 1] ->
 is_zero(Store.acc 43598%num(lane_store ex))=false ->
 Store.acc 7967%num(lane_store ex)=from_nat 3 1.
Proof.
 move=>[[FU _]|[FU _]] Idle Port Trigger;first exact FU.
 have [L S]:=IMCExceptionInactiveLSU.IMCExceptionInactiveLSU.inactive ex Idle
    ltac:(rewrite Port FU;reflexivity).
 by rewrite (IMCExceptionMisalignmentWires.IMCExceptionMisalignmentWires.source_bits ex) L S in Trigger.
Qed.
Lemma fields_from_format d r (b:bool) :
 low 39(Store.acc 43615%num d)=low 39(effective r) ->
 low 64(Store.acc (if b then 15116%num else 15120%num) r)=effective r ->
 canonical (effective r) -> address_fields d r b.
Proof.
 move=>Bus Full Format. unfold address_fields. split;last by rewrite Full.
 by rewrite Bus -Full (low_low _ (erefl true:39<=64)).
Qed.

Section Pair.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (initial:LoCircuit.LoCircuit.circuit_state) (whole:seq (seq (VarOrder.T*bits))).
Local Notation adjacent := (link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole).
Context (ex before after:point choices) (events:seq ledger_event) (owner:nat).
Hypothesis L0:adjacent ex before.
Hypothesis L1:adjacent before after.
Hypothesis E1:LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
 1 [::lo_module_0] 0%num [::] (states choices before) (inputs choices after) false=Some (states choices after).
Hypothesis Origin:EXFunctionHistory.EXFunctionHistory.origin_history choices (cycle choices ex) (states choices ex)
   (tokens choices ex) (stores choices ex).
Hypothesis Ledger:ledger_history choices (cycle choices before)(states choices before)(tokens choices before)(stores choices before) events.
Hypothesis Bank:is_zero (Store.acc 1297%num(wires before))=true ->
    RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(view_state(actual choices before)).
Hypothesis Slot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=Some owner.
Hypothesis Idle:Store.acc 44938%num(wires ex)=zeros 3.

Theorem address op :
 is_zero(Store.acc (key op) (wires after))=false ->
 Store.acc 7967%num(wires ex)=from_nat 3 1 ->
 memory_pattern (wires after) ->
 low 39(Store.acc 43615%num(wires ex))=low 39(effective (wires after)).
Proof.
 move=>Active FU Pattern.
 have [Valid [_ Decoded]]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw (actual choices after) op Active.
 have [issue [At [Issued Bus]]]:=IMCExceptionFaultAddressIssue.IMCExceptionFaultAddressIssue.from_issue
   choices initial whole ex before after owner L0 L1 Origin Slot Idle FU.
 rewrite Bus. exact(same_sum choices initial whole before after events owner issue L1 E1 Ledger Bank Slot
   At Issued Valid Decoded Pattern).
Qed.

Theorem paired op :
 fault_owner(wires ex) ->
 Store.acc 41573%num(wires ex)=[::Store.acc 7967%num(wires ex)==from_nat 3 1] ->
 selected_fault (wires after) op -> dut_selected (actual choices ex) (index (kind op)) ->
 address_format (wires after) (kind op) -> address_for (wires ex) (wires after) (kind op).
Proof.
 move=>Fault Port [Active Event] Selected Format.
 have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw (actual choices after) op Active.
 have Pattern:=IMCExceptionReferenceFaultPattern.IMCExceptionReferenceFaultPattern.selected (actual choices after) op Valid Active.
 have Payload:=fault_payload (actual choices after) op Valid Active Event.
 have Low:is_zero(Store.acc 43598%num(wires ex))=false -> memory_pattern(wires after) ->
   low 39(Store.acc 43615%num(wires ex))=low 39(effective(wires after)).
 { move=>Mis. exact(address op Active (fu_from_misaligned (actual choices ex) Fault Idle Port Mis)). }
 destruct op;try exact I.
 all: first [exact(fields_from_format _ _ false
    (Low (load_trigger (actual choices ex) Selected) (or_introl Pattern)) Payload Format) |
    exact(fields_from_format _ _ true
    (Low (store_trigger (actual choices ex) Selected) (or_intror Pattern)) Payload Format)].
Qed.
End Pair.
End IMCExceptionFaultAddressPair.
