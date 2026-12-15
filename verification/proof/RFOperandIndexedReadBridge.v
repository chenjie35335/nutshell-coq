From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFLedgerPhysicalDirectBefore RFPhaseIndexedReadBridge RFSelectedRegisterReadAgreement RFSelectedRegisterRightReadAgreement ReferenceRFIndexedRead RFIssueZeroOperands.
Module RFOperandIndexedReadBridge.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.




(* A local induction hypothesis for exactly one architectural source lane.
   It is not a proposed final run/environment assumption. *)
Definition indexed_relation index(state:LoCircuit.LoCircuit.module_state):Prop:=
 0<index ->index<32 ->
 Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register(NutProof.RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.dut_lane index))(LoCircuit.LoCircuit.current_values state)=
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference(NutProof.RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.reference_lane index)))(LoCircuit.LoCircuit.next_registers state).
Lemma zero_relation state:indexed_relation 0 state.
Proof. move=>Bad. discriminate Bad. Qed.
Theorem read_from_before choices cycle older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices cycle s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)owner issue right:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 EXFunctionHistory.EXFunctionHistory.record_issue cycle(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue ->
 Store.acc(RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.kind right)issue=[::false] ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->indexed_relation(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc(RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.operand right)issue=
 Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after).
Proof.
 move=>Evaluate Slot At Kind IH.
 have Later:=ledger_next choices cycle older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices cycle.+1 s1 _ _ _ Later.
 have[actual[Recorded Operands]]:=RFLedgerPhysicalDirectBefore.RFLedgerPhysicalDirectBefore.recorded_operands_before choices cycle older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot.
 rewrite At in Recorded. injection Recorded as SameIssue. subst actual.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 have Clear:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
 { change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Slot.
   rewrite CheckerReset in Slot. destruct(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity. discriminate Slot. }
 have Previous:=IH Clear.
 have[o[i[s[t[m[issue_view[Prefix[Same Capture]]]]]]]]:=EXIssueRFReplay.EXIssueRFReplay.recorded_issue_prefix choices cycle.+1 s1 _ _ History owner issue At.
 have[Bound _]:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_index_properties issue_view(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(DUTForwardingSelectedWriter.DUTForwardingSelectedWriter.source_member right).
 rewrite -Same in Bound.
 change(is_true(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue<32))in Bound.
 case Zero:(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue==0).
 - have Index:=elimT eqP Zero. rewrite Index.
   exact(RFIssueZeroOperands.RFIssueZeroOperands.same_history_reference_zero choices cycle.+1 s1 _ _ History s0 i1 after owner issue right At Index Kind).
 - have Positive:0<EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue by rewrite lt0n Zero.
   have Member:List.In(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue)(iota 1 31).
   { apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in. rewrite mem_iota. apply/andP;split;[exact Positive|exact Bound]. }
   have[PIndex[RIndex Register]]:=proj1(List.Forall_forall _ _)NutProof.RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.paired_fields _ Member.
   have[PM RM]:=NutProof.RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.pair_members _ Positive Bound.
   have Read:=Operands right _ PM (Logic.eq_sym PIndex)Kind.
   have Correspondence:=Previous Positive Bound.
   have Carry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference(NutProof.RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.reference_lane(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue)))choices _ _ _ _ _ _ _ before after(lane_member _ RM).
   rewrite -Register Carry -Correspondence. exact Read.
Qed.
End RFOperandIndexedReadBridge.
Print Assumptions RFOperandIndexedReadBridge.read_from_before.
