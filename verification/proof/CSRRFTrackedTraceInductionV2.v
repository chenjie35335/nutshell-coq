From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseTraceInduction CSRProofSupportMscratchFilteredHistory.
Module CSRRFTrackedTraceInductionV2.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=CSRProofSupportMscratchFilteredState.CSRProofSupportMscratchFilteredState.
(* The boolean is a proof-side history annotation. It can be dropped after an
   unsupported CSR effect and recovered by a proved overwrite/reset event.
   Policy must be instantiated with instruction/control conditions, never
   with RF/CSR correspondence or a local proof obligation. *)
Definition policy_type:=nat->option Store.t->bool->Store.t->Store.t->bool->Prop.
Inductive supported {choices}(Policy:policy_type):
 forall k states tokens stores events,ledger_history choices k states tokens stores events->option Store.t->bool->Prop:=
| supported_first:forall initial_inputs initial k inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states)
 (Initialize:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]initial_inputs true=Some initial)
 (Evaluate:LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::NutCoreModel.lo_module_0]0%num[::]initial inputs false=Some states),
 @supported choices Policy _ _ _ _ _(ledger_first choices initial_inputs initial k inputs states view Initialize Evaluate) None true
| supported_next:forall k older i0 s0 i1 s1 tokens stores events
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (Past:ledger_history choices k s0 tokens stores events)
 (Evaluate:LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1)
 previous tracking next_tracking,
 @supported choices Policy _ _ _ _ _ Past previous tracking ->
 Policy k previous tracking(A.lane_store before)(A.lane_store after)next_tracking ->
 @supported choices Policy _ _ _ _ _(ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Past Evaluate)(Some(A.lane_store before))next_tracking.
Arguments supported {choices} Policy {k states tokens stores events} History previous tracking.
Definition relation {choices phase older inputs states}
 (view:V.edge_view choices phase older inputs states) previous tracking:Prop:=
 (is_zero(Store.acc 1297%num(A.lane_store view))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state view)) /\
 (tracking=true ->F.invariant states previous(A.lane_store view)).
Definition step_handler choices(Policy:policy_type):Prop:=
 forall k older i0 s0 i1 s1 tokens stores events
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 previous tracking next_tracking
 (Past:ledger_history choices k s0 tokens stores events),
 supported Policy Past previous tracking ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 Policy k previous tracking(A.lane_store before)(A.lane_store after)next_tracking ->
 relation before previous tracking ->relation after(Some(A.lane_store before))next_tracking.
Theorem ledger_joint_relation choices Policy:step_handler choices Policy ->
 forall k states tokens stores events(History:ledger_history choices k states tokens stores events)previous tracking,
 supported Policy History previous tracking ->
 forall older inputs(view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states),
 relation view previous tracking.
Proof.
 move=>Step k states tokens stores events History previous tracking Support.
 induction Support as
 [initial_inputs initial firstcycle firstinputs firststates first Initialize Evaluate
 |cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate previous tracking next_tracking Supported IH Event].
 - move=>older0 inputs0 view.
   have Same:V.view_state view=V.view_state first.
   { have Root:=V.view_root view. have Other:=V.view_root first. rewrite Root in Other. exact(Some_inj Other). }
   have SameStore:A.lane_store view=A.lane_store first by unfold A.lane_store;rewrite Same.
   unfold relation. rewrite Same SameStore. split.
   + move=>_. exact(RFPhaseCorrespondence.RFPhaseCorrespondence.first_evaluation_relation choices initial_inputs initial firstcycle firstinputs firststates first Initialize Evaluate).
   + move=>_. exists(V.view_state first). split;first exact(V.view_root first). split;first reflexivity.
     have[_ Zero]:=CSRProofSupportMscratchFilteredHistory.CSRProofSupportMscratchFilteredHistory.initial_current_zero choices initial_inputs initial firstcycle firstinputs firststates first Initialize.
     have Bubble:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle firstcycle)firstinputs firststates first Initialize.
     rewrite(CSRProofSupportMscratchFilteredHistory.CSRProofSupportMscratchFilteredHistory.invalid_zero_next first Bubble Zero).
     unfold F.expected. by case:(is_zero(Store.acc 8902%num(A.lane_store first))).
 - move=>older0 inputs0 view.
   have Same:V.view_state view=V.view_state after.
   { have Root:=V.view_root view. have Other:=V.view_root after. rewrite Root in Other. exact(Some_inj Other). }
   have SameStore:A.lane_store view=A.lane_store after by unfold A.lane_store;rewrite Same.
   have Previous:=IH older i0 before.
   have Result:=Step cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after previous tracking next_tracking Past Supported Evaluate Event Previous.
   unfold relation in Result|-*. by rewrite Same SameStore.
Qed.
Print Assumptions ledger_joint_relation.
End CSRRFTrackedTraceInductionV2.
