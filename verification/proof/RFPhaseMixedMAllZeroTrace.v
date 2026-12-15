From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllFaultZeroTrace MInstructionZeroDestinationStep.
Module RFPhaseMixedMAllZeroTrace.







Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* All13 reference-selected M instructions with rd=0 are admitted through
   one structural no-update branch, without caller FU/rd/wen cuts or signed
   DIV bad-pair exclusions. Existing normal, legacy and fault-zero domains
   remain included. The RF conclusion retains the existing actual reset-clear
   observation guard; physical reset behavior is preserved by the local step. *)
Definition zero_event(before after:Store.t):Prop:=
 exists op:MInstructionFamilyDecode.MInstructionFamilyDecode.operation,
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)after)=false /\
 Store.acc 15936%num after=from_nat 5 0.
Definition allowed k before after:=NutProof.RFPhaseMixedMAllFaultZeroTrace.RFPhaseMixedMAllFaultZeroTrace.allowed k before after \/zero_event before after.
Theorem old_step_included k before after:NutProof.RFPhaseMixedMAllFaultZeroTrace.RFPhaseMixedMAllFaultZeroTrace.allowed k before after ->allowed k before after.
Proof. move=>Event. left;exact Event. Qed.
Theorem active_handler choices:NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof.
 move=>k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset Event Previous.
 destruct Event as[OldEvent|[op[Active Destination]]].
 - exact(NutProof.RFPhaseMixedMAllFaultZeroTrace.RFPhaseMixedMAllFaultZeroTrace.active_handler choices k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset OldEvent Previous).
 - exact(NutProof.MInstructionZeroDestinationStep.MInstructionZeroDestinationStep.zero_destination_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after op owner Evaluate Slot Active Destination Reset Previous).
Qed.
Theorem old_history_included choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllFaultZeroTrace.RFPhaseMixedMAllFaultZeroTrace.allowed History ->NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof.
 move=>Support. induction Support as
 [initial_inputs initial firstcycle firstinputs firststates first Initialize Evaluate
 |cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate Supported IH Event].
 - constructor.
 - exact(@NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported_next choices allowed cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate IH(or_introl Event)).
Qed.
Theorem old_run_included choices initial whole:
 NutProof.RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole NutProof.RFPhaseMixedMAllFaultZeroTrace.RFPhaseMixedMAllFaultZeroTrace.allowed ->NutProof.RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof.
 move=>Support prefix future k older edge_inputs states sample next before after Whole Length Prefix Evaluate.
 left. exact(Support prefix future k older edge_inputs states sample next before after Whole Length Prefix Evaluate).
Qed.
Theorem ledger_phase_relation choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History ->
 forall older inputs(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states),
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Proof. exact(NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.ledger_phase_relation choices allowed(active_handler choices)k states tokens stores events History). Qed.
End RFPhaseMixedMAllZeroTrace.
