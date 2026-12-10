From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFLedgerPhysicalValues ReferenceRFLedgerValues.
Module RFPhaseCorrespondence.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* The checker compares DUT current storage with reference combinational next.
   This is the phase relation to establish under the actual assertion guard,
   not an assumed protocol. *)
Definition state_relation (state:LoCircuit.LoCircuit.module_state):Prop:=
 forall p d,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ->
 Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(LoCircuit.LoCircuit.current_values state)=
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.next_registers state).
Theorem empty_ledger_relation choices k states tokens stores
 (History:ledger_history choices k states tokens stores [::])older inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states):
 state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Proof.
 move=>p d DMember RMember Index.
 have[state[Root Bank]]:=RFLedgerPhysicalValues.RFLedgerPhysicalValues.ledger_bank p choices k states tokens stores [::]DMember History.
 have Same:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other. exact(Some_inj Other). }
 subst state.
 have Next:=ReferenceRFLedgerValues.ReferenceRFLedgerValues.ledger_next_values choices k states tokens stores [::]History older inputs view d RMember.
 have Tokens:=RFReferenceTokenLedger.RFReferenceTokenLedger.ledger_tokens choices k states tokens stores [::]History.
 rewrite Bank Next Tokens.
 cbn[foldr RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay RFReferenceTokenLedger.RFReferenceTokenLedger.replay_tokens apply_event owned_transition event_store event_owner replay EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token].
 unfold apply_event,owned_transition. cbn[event_store event_owner].
 destruct(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem first_evaluation_relation choices initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::NutCoreModel.lo_module_0]0%num[::]initial inputs false=Some states ->
 state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Proof.
 move=>Initialize Evaluate.
 exact(empty_ledger_relation choices k states _ _ (ledger_first choices initial_inputs initial k inputs states view Initialize Evaluate)initial inputs view).
Qed.
Print Assumptions empty_ledger_relation.
Print Assumptions first_evaluation_relation.
End RFPhaseCorrespondence.
