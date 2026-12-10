From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseIdlePreservation.
Module RFPhaseTraceInduction.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
(* Allowed is to be instantiated with actual instruction/control conditions.
   The induction obligation is only the actual immediately preceding state;
   it does not quantify over unrelated histories. *)
Inductive supported {choices}(Allowed:nat->Store.t->Store.t->Prop):
 forall k states tokens stores events,ledger_history choices k states tokens stores events->Prop:=
| supported_first:forall initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states)
 (Initialize:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]initial_inputs true=Some initial)
 (Evaluate:LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::NutCoreModel.lo_module_0]0%num[::]initial inputs false=Some states),
 @supported choices Allowed _ _ _ _ _(ledger_first choices initial_inputs initial k inputs states view Initialize Evaluate)
| supported_next:forall k older i0 s0 i1 s1 tokens stores events
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (Past:ledger_history choices k s0 tokens stores events)
 (Evaluate:LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1),
 @supported choices Allowed _ _ _ _ _ Past ->
 Allowed k(ActualRegisterLane.ActualRegisterLane.lane_store before)(ActualRegisterLane.ActualRegisterLane.lane_store after) ->
 @supported choices Allowed _ _ _ _ _(ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Past Evaluate).
Arguments supported {choices} Allowed {k states tokens stores events} History.
Definition active_step_handler choices(Allowed:nat->Store.t->Store.t->Prop):Prop:=
 forall k older i0 s0 i1 s1 tokens stores events
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner,
 ledger_history choices k s0 tokens stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 Allowed k(ActualRegisterLane.ActualRegisterLane.lane_store before)(ActualRegisterLane.ActualRegisterLane.lane_store after) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Theorem ledger_phase_relation choices Allowed:active_step_handler choices Allowed ->
 forall k states tokens stores events(History:ledger_history choices k states tokens stores events),
 supported Allowed History ->
 forall older inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states),
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Proof.
 move=>Active k states tokens stores events History Support.
 induction Support as
 [initial_inputs initial firstcycle firstinputs firststates first Initialize Evaluate
 |cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate Supported IH AllowedStep].
 - move=>older0 inputs0 view Reset.
   have Same:ActualFlatEdgeView.ActualFlatEdgeView.view_state view=ActualFlatEdgeView.ActualFlatEdgeView.view_state first.
   { have Root:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root first. rewrite Root in Other. exact(Some_inj Other). }
   rewrite Same. exact(RFPhaseCorrespondence.RFPhaseCorrespondence.first_evaluation_relation choices initial_inputs initial firstcycle firstinputs firststates first Initialize Evaluate).
 - move=>older0 inputs0 view Reset.
   have Same:ActualFlatEdgeView.ActualFlatEdgeView.view_state view=ActualFlatEdgeView.ActualFlatEdgeView.view_state after.
   { have Root:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root after. rewrite Root in Other. exact(Some_inj Other). }
   have SameStore:ActualRegisterLane.ActualRegisterLane.lane_store view=ActualRegisterLane.ActualRegisterLane.lane_store after by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite Same.
   rewrite SameStore in Reset. rewrite Same.
   have Previous:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before).
   { exact(IH older i0 before). }
   case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens0))=>[owner|].
   + exact(Active cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after owner Past Evaluate Slot Reset AllowedStep Previous).
   + exact(RFPhaseIdlePreservation.RFPhaseIdlePreservation.idle_step choices cycle older i0 s0 i1 s1 tokens0 stores0 events0 before after Past Evaluate Slot Reset Previous).
Qed.
Lemma unrestricted_supported choices k states tokens stores events(History:ledger_history choices k states tokens stores events):supported(fun _ _ _=>True)History.
Proof.
 revert k states tokens stores events History. fix IH 6.
 intros k states tokens stores events History.
 destruct History as[initial_inputs initial cycle inputs states view Initialize Evaluate|cycle older i0 s0 i1 s1 tokens stores events before after Past Evaluate].
 - constructor.
 - apply supported_next;[exact(IH _ _ _ _ _ Past)|exact I].
Qed.
Print Assumptions ledger_phase_relation.
Print Assumptions unrestricted_supported.
End RFPhaseTraceInduction.
