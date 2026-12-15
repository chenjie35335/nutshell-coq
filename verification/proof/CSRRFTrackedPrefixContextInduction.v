From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CSRRFTrackedTraceInductionV2 CSRProofSupportMscratchFilteredState CheckerValidInitialization CSRProofSupportMscratchInitialFacts.
Module CSRRFTrackedPrefixContextInduction.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.





(* Context is actual execution-prefix information (including original Along),
   not an RF/CSR equality assumption. Every prefix must be constructed from
   the same generated run when this generic induction is instantiated. *)
Inductive ledger_prefix {choices}:
 forall k states tokens stores events,ledger_history choices k states tokens stores events ->
 forall j later_states later_tokens later_stores later_events,
 ledger_history choices j later_states later_tokens later_stores later_events ->Prop:=
| prefix_same:forall k states tokens stores events(History:ledger_history choices k states tokens stores events),
 @ledger_prefix choices _ _ _ _ _ History _ _ _ _ _ History
| prefix_next:forall k0 states0 tokens0 stores0 events0(H0:ledger_history choices k0 states0 tokens0 stores0 events0)
 k older i0 s0 i1 s1 tokens stores events
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (Past:ledger_history choices k s0 tokens stores events)
 (Evaluate:LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1),
 @ledger_prefix choices _ _ _ _ _ H0 _ _ _ _ _ Past ->
 @ledger_prefix choices _ _ _ _ _ H0 _ _ _ _ _(ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Past Evaluate).
Arguments ledger_prefix {choices k states tokens stores events} History {j later_states later_tokens later_stores later_events} Later.
Definition all_context {choices}(Context:nat->LoCircuit.LoCircuit.circuit_state->Prop)
 {k states tokens stores events}(History:ledger_history choices k states tokens stores events):Prop:=
 forall j previous oldtokens oldstores oldevents(Past:ledger_history choices j previous oldtokens oldstores oldevents),
 ledger_prefix Past History ->Context j previous.
Lemma current_context choices Context k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 all_context Context History ->Context k states.
Proof. move=>Contexts. exact(Contexts k states tokens stores events History(prefix_same k states tokens stores events History)). Qed.
Definition step_handler choices(Policy:CSRRFTrackedTraceInductionV2.CSRRFTrackedTraceInductionV2.policy_type)(Context:nat->LoCircuit.LoCircuit.circuit_state->Prop):Prop:=
 forall k older i0 s0 i1 s1 tokens stores events
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 previous tracking next_tracking
 (Past:ledger_history choices k s0 tokens stores events),
 CSRRFTrackedTraceInductionV2.CSRRFTrackedTraceInductionV2.supported Policy Past previous tracking ->all_context Context Past ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 Policy k previous tracking(ActualRegisterLane.ActualRegisterLane.lane_store before)(ActualRegisterLane.ActualRegisterLane.lane_store after)next_tracking ->
 CSRRFTrackedTraceInductionV2.CSRRFTrackedTraceInductionV2.relation before previous tracking ->CSRRFTrackedTraceInductionV2.CSRRFTrackedTraceInductionV2.relation after(Some(ActualRegisterLane.ActualRegisterLane.lane_store before))next_tracking.
Theorem ledger_joint_relation choices Policy Context:step_handler choices Policy Context ->
 forall k states tokens stores events(History:ledger_history choices k states tokens stores events)previous tracking,
 forall (Support:CSRRFTrackedTraceInductionV2.CSRRFTrackedTraceInductionV2.supported Policy History previous tracking), all_context Context History ->
 forall older inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states),
 CSRRFTrackedTraceInductionV2.CSRRFTrackedTraceInductionV2.relation view previous tracking.
Proof.
 move=>Step k states tokens stores events History previous tracking Support.
 induction Support as
 [initial_inputs initial firstcycle firstinputs firststates first Initialize Evaluate
 |cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate previous tracking next_tracking Supported IH Event].
 - move=>Contexts older0 inputs0 view.
   have Same:ActualFlatEdgeView.ActualFlatEdgeView.view_state view=ActualFlatEdgeView.ActualFlatEdgeView.view_state first.
   { have Root:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root first. rewrite Root in Other. exact(Some_inj Other). }
   have SameStore:ActualRegisterLane.ActualRegisterLane.lane_store view=ActualRegisterLane.ActualRegisterLane.lane_store first by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite Same.
   unfold CSRRFTrackedTraceInductionV2.CSRRFTrackedTraceInductionV2.relation. rewrite Same SameStore. split.
   + move=>_. exact(RFPhaseCorrespondence.RFPhaseCorrespondence.first_evaluation_relation choices initial_inputs initial firstcycle firstinputs firststates first Initialize Evaluate).
   + move=>_. exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state first). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root first). split;first reflexivity.
     have[_ Zero]:=CSRProofSupportMscratchInitialFacts.CSRProofSupportMscratchInitialFacts.initial_current_zero choices initial_inputs initial firstcycle firstinputs firststates first Initialize.
     have Bubble:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle firstcycle)firstinputs firststates first Initialize.
     rewrite(CSRProofSupportMscratchInitialFacts.CSRProofSupportMscratchInitialFacts.invalid_zero_next first Bubble Zero).
     unfold CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.expected. by case:(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store first))).
 - move=>Contexts older0 inputs0 view.
   have Same:ActualFlatEdgeView.ActualFlatEdgeView.view_state view=ActualFlatEdgeView.ActualFlatEdgeView.view_state after.
   { have Root:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root after. rewrite Root in Other. exact(Some_inj Other). }
   have SameStore:ActualRegisterLane.ActualRegisterLane.lane_store view=ActualRegisterLane.ActualRegisterLane.lane_store after by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite Same.
   have PastContexts:all_context Context Past.
   { move=>j previous0 oldtokens oldstores oldevents H0 Prefix.
     exact(Contexts j previous0 oldtokens oldstores oldevents H0(@prefix_next choices j previous0 oldtokens oldstores oldevents H0 cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate Prefix)). }
   have Previous:=IH PastContexts older i0 before.
   have Result:=Step cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after previous tracking next_tracking Past Supported PastContexts Evaluate Event Previous.
   unfold CSRRFTrackedTraceInductionV2.CSRRFTrackedTraceInductionV2.relation in Result|-*. by rewrite Same SameStore.
Qed.
Print Assumptions ledger_joint_relation.
End CSRRFTrackedPrefixContextInduction.
