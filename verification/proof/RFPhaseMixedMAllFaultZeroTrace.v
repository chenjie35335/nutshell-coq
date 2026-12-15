From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllComparisonTrace MInstructionFaultRFCompatibility MInstructionFU3WriteDisabled.
Module RFPhaseMixedMAllFaultZeroTrace.







Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* Add benign fault-substituted M instructions at rd=0. The signed DIV
   reference bad-pair rule remains in the old normal writeback branch only;
   this branch computes no DUT GPR write and needs no arithmetic pair cut.
   As with the existing trace induction, RF conclusions are supplied under
   the actual after-view reset-clear guard, not as a global no-reset assume. *)
Definition fault_zero_event(before after:Store.t):Prop:=
 exists op:MInstructionFamilyDecode.MInstructionFamilyDecode.operation,
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)after)=false /\
 Store.acc 7879%num before=from_nat 3 3 /\
 to_nat(Store.acc 15936%num after)=0.
Definition allowed k before after:=NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.allowed k before after \/fault_zero_event before after.
Theorem old_step_included k before after:NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.allowed k before after ->allowed k before after.
Proof. move=>Event. left;exact Event. Qed.
Theorem active_handler choices:NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof.
 move=>k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset Event Previous.
 destruct Event as[OldEvent|[op[Active[FU Destination]]]].
 - exact(NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.active_handler choices k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset OldEvent Previous).
 - have[enqueue[source[Earlier[Capture[Raw[Fault Disabled]]]]]]:=MInstructionFU3WriteDisabled.MInstructionFU3WriteDisabled.selected_fu3_wb_disabled choices k older i0 s0 i1 s1 tokens stores events Ledger before after op owner Evaluate Slot Active FU.
   move=>p d DMember RMember Index.
   apply(proj2(NutProof.MInstructionFaultRFCompatibility.MInstructionFaultRFCompatibility.disabled_lane_iff choices k older i0 s0 i1 s1 tokens stores events Ledger before after op owner p d Evaluate Slot Active Previous Disabled DMember RMember Index)).
   exact(NutProof.MInstructionFaultRFCompatibility.MInstructionFaultRFCompatibility.zero_destination_criterion op(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)Reset Destination p DMember).
Qed.
Theorem old_history_included choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.allowed History ->NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof.
 move=>Support. induction Support as
 [initial_inputs initial firstcycle firstinputs firststates first Initialize Evaluate
 |cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate Supported IH Event].
 - constructor.
 - exact(@NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported_next choices allowed cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate IH(or_introl Event)).
Qed.
Theorem old_run_included choices initial whole:
 NutProof.RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.allowed ->NutProof.RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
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
End RFPhaseMixedMAllFaultZeroTrace.
