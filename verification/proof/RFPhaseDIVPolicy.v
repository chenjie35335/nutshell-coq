From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseDIVNormalLocalStep RFPhaseTraceInduction RFPhaseSupportedRun.
Module RFPhaseDIVPolicy.






Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* Signed DIV retains every legacy event and adds full-range actual DIV
   events except the precise arithmetic pair affected by the reference bug.
   Instruction/FU and compatibility domains are intermediate evidence, not
   final minimal environment assumptions or original assertion completion. *)
Definition div_event(before after:Store.t):Prop:=
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIV)after)=false /\
 Store.acc 7879%num before=from_nat 3 2 /\
 ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.exceptional_pair
 (Store.acc 20102%num after)(Store.acc 22466%num after)=false.
Definition policy(Legacy:nat->Store.t->Store.t->Prop):nat->Store.t->Store.t->Prop:=
 fun k before after=>Legacy k before after \/div_event before after.
Theorem active_handler choices Legacy:
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices Legacy ->NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices(policy Legacy).
Proof.
 move=>Active k older i0 s0 i1 s1 tokens stores events before after owner History Evaluate Slot Reset Event Previous.
 destruct Event as[Old|[Reference[FU Compatible]]].
 - exact(Active k older i0 s0 i1 s1 tokens stores events before after owner History Evaluate Slot Reset Old Previous).
 - exact(RFPhaseDIVNormalLocalStep.RFPhaseDIVNormalLocalStep.normal_step choices k older i0 s0 i1 s1 tokens stores events History before after Evaluate Reference Reset FU Compatible Previous).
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
End RFPhaseDIVPolicy.
