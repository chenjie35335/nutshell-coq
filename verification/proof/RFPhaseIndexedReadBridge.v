From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFPhaseFullReadBridge RFIssueZeroOperands.
Module RFPhaseIndexedReadBridge.
Definition dut_lane index := nth (hd (DUTRFSharedMetadata.DUTRFSharedMetadata.lane 1 1) DUTRFSharedMetadata.DUTRFSharedMetadata.lanes) DUTRFSharedMetadata.DUTRFSharedMetadata.lanes index.-1.
Definition reference_lane index := nth (hd (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.LaneLayout (hd (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.mk_reference_lane 0 0%num 0%num 0%num 0%num 0%num 0%num 0%num 0%num 0%num 0%num 0%num 0%num [::]) ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes) 1 [::]) ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes) ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes index.-1.
Lemma paired_fields : List.Forall(fun index=>
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index(dut_lane index)=index /\
 ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference(reference_lane index))=index /\
 ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference(reference_lane index))=ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier index)(iota 1 31).
Proof. repeat constructor. Qed.
Lemma pair_members index:0<index ->index<32 ->
 List.In(dut_lane index)DUTRFSharedMetadata.DUTRFSharedMetadata.lanes /\
 List.In(reference_lane index)ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes.
Proof.
 destruct index as[|index];first discriminate. move=>Positive Bound. split.
 - apply ReferenceAddPathTypeMembers.type_source_nth_member. exact Bound.
 - apply ReferenceAddPathTypeMembers.type_source_nth_member. exact Bound.
Qed.
Theorem preceding_relation_indexed_reads choices k states tokens stores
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
 forall right,Store.acc(RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.kind right)issue_store=[::false] ->
 Store.acc(RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.operand right)issue_store=
 Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue_store))(ActualRegisterLane.ActualRegisterLane.lane_store current)).
Proof.
 intro Slot.
 have[issue[cycle[older[inputs0[states0[inputs1[past_tokens[past_stores[before[after[At[Cycle[Past[Reset Reads]]]]]]]]]]]]]]:=RFPhaseFullReadBridge.RFPhaseFullReadBridge.preceding_relation_reads choices k states tokens stores History current_older current_inputs current owner Slot.
 exists issue,cycle,older,inputs0,states0,inputs1,past_tokens,past_stores,before,after.
 split;first exact At. split;first exact Cycle. split;first exact Past. split;first exact Reset.
 move=>Previous right Kind.
 have[o[i[s[t[m[issue_view[Prefix[Same Capture]]]]]]]]:=EXIssueRFReplay.EXIssueRFReplay.recorded_issue_prefix choices k states tokens stores History owner issue At.
 have[Bound _]:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_index_properties issue_view (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(DUTForwardingSelectedWriter.DUTForwardingSelectedWriter.source_member right).
 rewrite -Same in Bound.
 change(is_true(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue<32))in Bound.
 case Zero:(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue==0).
 - have Index:=elimT eqP Zero. rewrite Index.
   exact(RFIssueZeroOperands.RFIssueZeroOperands.same_history_reference_zero choices k states tokens stores History current_older current_inputs current owner issue right At Index Kind).
 - have Positive:0<EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue by rewrite lt0n Zero.
   have Member:List.In(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue)(iota 1 31).
   { apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in. rewrite mem_iota. apply/andP;split;[exact Positive|exact Bound]. }
   have[PIndex[RIndex Register]]:=proj1(List.Forall_forall _ _)paired_fields _ Member.
   have[PM RM]:=pair_members _ Positive Bound.
   rewrite -Register. apply(Reads Previous right _ _ PM RM);[by rewrite PIndex RIndex|symmetry;exact PIndex|exact Kind].
Qed.
Print Assumptions paired_fields.
Print Assumptions preceding_relation_indexed_reads.
End RFPhaseIndexedReadBridge.
