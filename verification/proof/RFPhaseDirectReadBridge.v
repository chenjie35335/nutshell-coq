From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFLedgerPhysicalDirectBefore RFPhaseIndexedReadBridge RFSelectedRegisterReadAgreement RFSelectedRegisterRightReadAgreement ReferenceRFIndexedRead RFIssueZeroOperands.
Module RFPhaseDirectReadBridge.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.




Theorem reads_from_before choices cycle older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices cycle s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 exists issue,
 EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue /\
 forall right,Store.acc(RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.kind right)issue=[::false] ->
 Store.acc(RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.operand right)issue=
 Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue))(ActualRegisterLane.ActualRegisterLane.lane_store after).
Proof.
 move=>Evaluate Slot IH.
 have Later:=ledger_next choices cycle older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices cycle.+1 s1 _ _ _ Later.
 have[issue[At Operands]]:=RFLedgerPhysicalDirectBefore.RFLedgerPhysicalDirectBefore.recorded_operands_before choices cycle older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 have Clear:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
 { change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Slot.
   rewrite CheckerReset in Slot. destruct(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity. discriminate Slot. }
 have Previous:=IH Clear.
 exists issue. split;first exact At.
 move=>right Kind.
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
   have[PIndex[RIndex Register]]:=proj1(List.Forall_forall _ _)RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.paired_fields _ Member.
   have[PM RM]:=RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.pair_members _ Positive Bound.
   have Read:=Operands right _ PM (Logic.eq_sym PIndex)Kind.
   have Correspondence:=Previous _ _ PM RM ltac:(by rewrite PIndex RIndex).
   have Carry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference(RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.reference_lane(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue)))choices _ _ _ _ _ _ _ before after(lane_member _ RM).
   rewrite -Register Carry -Correspondence. exact Read.
Qed.
Theorem selected_reads_from_before choices cycle older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices cycle s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)owner issue ex1 wb1 ex2 wb2:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 ->
 Store.acc 8103%num issue=[::false] ->Store.acc 8102%num issue=[::false] ->
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 8099%num issue ->
 Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 8098%num issue ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 issue)=Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store after) /\
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue)=Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store after).
Proof.
 move=>Evaluate Slot At Flags Kind1 Kind2 Index1 Index2 IH.
 have Later:=ledger_next choices cycle older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices cycle.+1 s1 _ _ _ Later.
 have[actual[Recorded Reads]]:=reads_from_before choices cycle older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot IH.
 rewrite At in Recorded. injection Recorded as Equal. subst actual.
 have Left:=Reads false Kind1. have Right:=Reads true Kind2.
 have R1:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port after RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_member.
 have R2:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.second_port after RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.second_port_member.
 cbn zeta in R1,R2.
 rewrite RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_source RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_root in R1.
 rewrite RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.second_port_source RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.second_port_root in R2.
 split.
 - rewrite(RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.recorded_left_selected choices cycle.+1 s1 _ _ History owner issue ex1 wb1 ex2 wb2 At Flags Kind1)Left R1 Index1. reflexivity.
 - rewrite(RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.recorded_right_selected choices cycle.+1 s1 _ _ History owner issue ex1 wb1 ex2 wb2 At Flags Kind2)Right R2 Index2. reflexivity.
Qed.
Print Assumptions reads_from_before.
Print Assumptions selected_reads_from_before.
End RFPhaseDirectReadBridge.
