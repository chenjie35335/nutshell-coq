From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require WordAddCaptureCausality WordAddLedgerCaptureCause RFPhaseMixedMAllWordAddTrace RFPhaseMixedMAllADDWTrace RFPhaseADDIWPolicy RFPhaseADDWPolicy RFPhaseTraceInduction.
Module WordAddCausalMixedStep.







Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem selected_normal_included k before after op:
 is_zero(Store.acc(NutProof.WordAddCaptureCausality.WordAddCaptureCausality.guard op)after)=false ->Store.acc 7879%num before=from_nat 3 0 ->NutProof.RFPhaseMixedMAllWordAddTrace.RFPhaseMixedMAllWordAddTrace.allowed k before after.
Proof. move=>Active FU. destruct op;[left;right|right];exact(conj Active FU). Qed.
(* This converse establishes that the causal bridge preserves every old
   selected normal ADDW/ADDIW event; its source-clear condition is recovered
   from the same history, never imposed on unrelated captures. *)
Theorem old_normal_has_capture_clear choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NutProof.WordAddCaptureCausality.WordAddCaptureCausality.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 ->
 exists owner enqueue source,
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 NutProof.WordAddCaptureCausality.WordAddCaptureCausality.pattern op(Store.acc 3388%num source) /\NutProof.WordAddCaptureCausality.WordAddCaptureCausality.frontend_clear source.
Proof.
 move=>Evaluate Active FU.
 have[owner[enqueue[source[Slot[Earlier[Capture[Pattern[Value Clear]]]]]]]]:=NutProof.WordAddLedgerCaptureCause.WordAddLedgerCaptureCause.selected_capture_fu choices k older i0 s0 i1 s1 tokens stores events Ledger before after op Evaluate Active.
 exists owner,enqueue,source. exact(conj Slot(conj Earlier(conj Capture(conj Pattern(proj1 Clear FU))))).
Qed.
(* All actual capture/reset/flush branches remain represented. The current
   word edge need not already be supported by the old trace. Only the prefix
   support supplies the established RF IH; before-FU0 is derived internally
   when this same retained capture is clear. Fault substitution remains an
   explicit FU3 conclusion, not a global no-fault requirement. *)
Theorem selected_capture_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op
 (Evaluate:LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1):
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllWordAddTrace.RFPhaseMixedMAllWordAddTrace.allowed Ledger ->
 is_zero(Store.acc(NutProof.WordAddCaptureCausality.WordAddCaptureCausality.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists owner enqueue source,
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 NutProof.WordAddCaptureCausality.WordAddCaptureCausality.pattern op(Store.acc 3388%num source) /\
 (NutProof.WordAddCaptureCausality.WordAddCaptureCausality.frontend_clear source ->
  NutProof.RFPhaseMixedMAllWordAddTrace.RFPhaseMixedMAllWordAddTrace.allowed k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) /\
  NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllWordAddTrace.RFPhaseMixedMAllWordAddTrace.allowed(ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate) /\
  (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))) /\
 (~NutProof.WordAddCaptureCausality.WordAddCaptureCausality.frontend_clear source ->Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 3).
Proof.
 move=>Supported Active.
 have[owner[enqueue[source[Slot[Earlier[Capture[Pattern[Value Clear]]]]]]]]:=NutProof.WordAddLedgerCaptureCause.WordAddLedgerCaptureCause.selected_capture_fu choices k older i0 s0 i1 s1 tokens stores events Ledger before after op Evaluate Active.
 have Previous:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before).
 { exact(NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.ledger_phase_relation choices NutProof.RFPhaseMixedMAllWordAddTrace.RFPhaseMixedMAllWordAddTrace.allowed(NutProof.RFPhaseMixedMAllWordAddTrace.RFPhaseMixedMAllWordAddTrace.active_handler choices)k s0 tokens stores events Ledger Supported older i0 before). }
 exists owner,enqueue,source.
 split;first exact Slot. split;first exact Earlier. split;first exact Capture. split;first exact Pattern.
 split.
 - move=>Normal. have FU:=proj2 Clear Normal.
   have Allowed:=selected_normal_included k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)op Active FU.
   split;first exact Allowed. split.
   + exact(@NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported_next choices NutProof.RFPhaseMixedMAllWordAddTrace.RFPhaseMixedMAllWordAddTrace.allowed k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate Supported Allowed).
   + move=>Reset. exact(NutProof.RFPhaseMixedMAllWordAddTrace.RFPhaseMixedMAllWordAddTrace.active_handler choices k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset Allowed Previous).
 - move=>NotNormal.
   case Fault:(is_zero(Store.acc 50659%num source))in Value.
   + exfalso. apply NotNormal. exact(proj1 Clear Value).
   + exact Value.
Qed.
End WordAddCausalMixedStep.
