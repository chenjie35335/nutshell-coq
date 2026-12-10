From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllFaultZeroTrace MInstructionZeroDestinationStep.
Module RFPhaseMixedMAllZeroTrace.
Module Old:=RFPhaseMixedMAllFaultZeroTrace.RFPhaseMixedMAllFaultZeroTrace.
Module R:=RFPhaseTraceInduction.RFPhaseTraceInduction.
Module Run:=RFPhaseSupportedRun.RFPhaseSupportedRun.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module F:=ReferenceMInstructionFields.ReferenceMInstructionFields.
Module Z:=MInstructionZeroDestinationStep.MInstructionZeroDestinationStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* All13 reference-selected M instructions with rd=0 are admitted through
   one structural no-update branch, without caller FU/rd/wen cuts or signed
   DIV bad-pair exclusions. Existing normal, legacy and fault-zero domains
   remain included. The RF conclusion retains the existing actual reset-clear
   observation guard; physical reset behavior is preserved by the local step. *)
Definition zero_event(before after:Store.t):Prop:=
 exists op:MInstructionFamilyDecode.MInstructionFamilyDecode.operation,
 is_zero(Store.acc(F.guard op)after)=false /\
 Store.acc 15936%num after=from_nat 5 0.
Definition allowed k before after:=Old.allowed k before after \/zero_event before after.
Theorem old_step_included k before after:Old.allowed k before after ->allowed k before after.
Proof. move=>Event. left;exact Event. Qed.
Theorem active_handler choices:R.active_step_handler choices allowed.
Proof.
 move=>k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset Event Previous.
 destruct Event as[OldEvent|[op[Active Destination]]].
 - exact(Old.active_handler choices k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset OldEvent Previous).
 - exact(Z.zero_destination_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after op owner Evaluate Slot Active Destination Reset Previous).
Qed.
Theorem old_history_included choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 R.supported Old.allowed History ->R.supported allowed History.
Proof.
 move=>Support. induction Support as
 [initial_inputs initial firstcycle firstinputs firststates first Initialize Evaluate
 |cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate Supported IH Event].
 - constructor.
 - exact(@R.supported_next choices allowed cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate IH(or_introl Event)).
Qed.
Theorem old_run_included choices initial whole:
 Run.run_support choices initial whole Old.allowed ->Run.run_support choices initial whole allowed.
Proof.
 move=>Support prefix future k older edge_inputs states sample next before after Whole Length Prefix Evaluate.
 left. exact(Support prefix future k older edge_inputs states sample next before after Whole Length Prefix Evaluate).
Qed.
Theorem ledger_phase_relation choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 R.supported allowed History ->
 forall older inputs(view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states),
 is_zero(Store.acc 1297%num(L.lane_store view))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state view).
Proof. exact(R.ledger_phase_relation choices allowed(active_handler choices)k states tokens stores events History). Qed.
End RFPhaseMixedMAllZeroTrace.
