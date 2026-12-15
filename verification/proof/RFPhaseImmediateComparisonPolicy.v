From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseSLTINormalLocalStep RFPhaseSLTIUNormalLocalStep RFPhaseTraceInduction RFPhaseSupportedRun.
Module RFPhaseImmediateComparisonPolicy.




Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* Intermediate extension only: FU0 is an internal event case whose final
   environmental minimality is not claimed. Legacy histories are preserved. *)
Definition comparison_event(before after:Store.t):Prop:=
 exists signed:bool,
 is_zero(Store.acc(if signed then 34575%num else 34500%num)after)=false /\
 Store.acc 7879%num before=from_nat 3 0.
Definition policy(Legacy:nat->Store.t->Store.t->Prop):nat->Store.t->Store.t->Prop:=
 fun k before after=>Legacy k before after \/comparison_event before after.
Theorem active_handler choices Legacy:
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices Legacy ->NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices(policy Legacy).
Proof.
 move=>Active k older i0 s0 i1 s1 tokens stores events before after owner History Evaluate Slot Reset Event Previous.
 destruct Event as[Old|[signed[Reference FU]]].
 - exact(Active k older i0 s0 i1 s1 tokens stores events before after owner History Evaluate Slot Reset Old Previous).
 - destruct signed.
   + exact(RFPhaseSLTINormalLocalStep.RFPhaseSLTINormalLocalStep.normal_step choices k older i0 s0 i1 s1 tokens stores events History before after Evaluate Reference Reset FU Previous).
   + exact(RFPhaseSLTIUNormalLocalStep.RFPhaseSLTIUNormalLocalStep.normal_step choices k older i0 s0 i1 s1 tokens stores events History before after Evaluate Reference Reset FU Previous).
Qed.
Theorem legacy_history_included choices Legacy k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported Legacy History ->NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported(policy Legacy)History.
Proof.
 move=>Support. induction Support as
 [initial_inputs initial firstcycle firstinputs firststates first Initialize Evaluate
 |cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate Supported IH Event].
 - constructor.
 - exact(@NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported_next choices(policy Legacy)cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate IH(or_introl Event)).
Qed.
Theorem legacy_run_included choices initial whole Legacy:
 NutProof.RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole Legacy ->NutProof.RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole(policy Legacy).
Proof.
 move=>Support prefix future k older edge_inputs states sample next before after Whole Length Prefix Evaluate.
 left. exact(Support prefix future k older edge_inputs states sample next before after Whole Length Prefix Evaluate).
Qed.
Theorem ledger_phase_relation choices Legacy:
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices Legacy ->
 forall k states tokens stores events(History:ledger_history choices k states tokens stores events),
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported(policy Legacy)History ->
 forall older inputs(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states),
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Proof.
 move=>Active. exact(NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.ledger_phase_relation choices(policy Legacy)(active_handler choices Legacy Active)).
Qed.
End RFPhaseImmediateComparisonPolicy.
