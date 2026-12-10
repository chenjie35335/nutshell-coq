From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFPhaseCorrespondence RFLedgerPhysicalFullCollapse.
Module RFPhaseFullReadBridge.
Theorem preceding_relation_reads choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)current_older current_inputs
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)current_older current_inputs states)owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists issue_store cycle older inputs0 states0 inputs1 past_tokens past_stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older inputs0 states0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states0 inputs1 states),
 stores owner=Some issue_store /\k=cycle.+1 /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states0 past_tokens past_stores /\
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true /\
 (RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before) ->
 forall right p d,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ->
 EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue_store=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p ->
 Store.acc(RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.kind right)issue_store=[::false] ->
 Store.acc(RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.operand right)issue_store=
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store current)).
Proof.
 intro Slot.
 have[issue_store[cycle[older[inputs0[states0[inputs1[past_tokens[past_stores[before[after[At[Cycle[Past Operands]]]]]]]]]]]]]:=RFLedgerPhysicalFullCollapse.RFLedgerPhysicalFullCollapse.same_issue_previous_operands choices k states tokens stores History owner Slot.
 have State:ActualFlatEdgeView.ActualFlatEdgeView.view_state after=ActualFlatEdgeView.ActualFlatEdgeView.view_state current.
 { have Root:=ActualFlatEdgeView.ActualFlatEdgeView.view_root after. have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root current. rewrite Root in Other. exact(Some_inj Other). }
 have CurrentStore:ActualRegisterLane.ActualRegisterLane.lane_store after=ActualRegisterLane.ActualRegisterLane.lane_store current by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite State.
 have[_[_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History) _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root current).
 rewrite Slot in Valid. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied]in Valid.
 have Event:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_valid_event choices _ _ _ _ _ _ _ before after.
 rewrite CurrentStore -Valid in Event.
 have NoCheckerReset:is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
 { destruct(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity. discriminate Event. }
 have[_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 have NoReset:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true by rewrite -Reset.
 exists issue_store,cycle,older,inputs0,states0,inputs1,past_tokens,past_stores,before,after.
 split;first exact At. split;first exact Cycle. split;first exact Past. split;first exact NoReset.
 intros Previous right p d DMember RMember SameIndex Index Kind.
 have Read:=Operands right p DMember Index Kind.
 have Correspondence:=Previous p d DMember RMember SameIndex.
 have Carry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)choices _ _ _ _ _ _ _ before after(ReferenceRFActiveEffect.ReferenceRFActiveEffect.lane_member d RMember).
 rewrite -CurrentStore Carry -Correspondence. exact Read.
Qed.
Print Assumptions preceding_relation_reads.
End RFPhaseFullReadBridge.
