From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFOperandIndexedViewReadBridge RFPhaseDirectReadBridge RFSelectedRegisterReadAgreement RFSelectedRegisterRightReadAgreement ReferenceRFIndexedRead.
From NutProof Require RFIndexedView.
Module RFOperandIndexedViewSelectedRead.

Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.



Definition kind right:VarOrder.T:=if right then 8102%num else 8103%num.
Definition index right:VarOrder.T:=if right then 8098%num else 8099%num.
Definition reference_index right:VarOrder.T:=if right then 36247%num else 21679%num.
Definition reference_data right:VarOrder.T:=if right then 22466%num else 20102%num.
Theorem selected_read_from_before_indexed viewkind choices cycle older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices cycle s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)owner issue ex1 wb1 ex2 wb2 right:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 EXFunctionHistory.EXFunctionHistory.record_issue cycle(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 ->
 Store.acc(kind right)issue=[::false] ->
 Store.acc(reference_index right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(index right)issue ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->NutProof.RFIndexedView.RFIndexedView.relation viewkind(EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 NutProof.RFIndexedView.RFIndexedView.project viewkind(LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand right(if right then ex2 else ex1)(if right then wb2 else wb1)issue))=NutProof.RFIndexedView.RFIndexedView.project viewkind(Store.acc(reference_data right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=>Evaluate Slot At Flags Kind Index IH.
 have Later:=ledger_next choices cycle older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices cycle.+1 s1 _ _ _ Later.
 have Read:=RFOperandIndexedViewReadBridge.RFOperandIndexedViewReadBridge.read_from_before viewkind choices cycle older i0 s0 i1 s1 tokens stores events Ledger before after owner issue right Evaluate Slot At Kind IH.
 destruct right;cbn[kind index reference_index reference_data]in Kind,Index,Read|-*.
 - have Ref:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.second_port after RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.second_port_member.
   cbn zeta in Ref. rewrite RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.second_port_source RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.second_port_root in Ref.
   rewrite(RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.recorded_right_selected choices cycle.+1 s1 _ _ History owner issue ex1 wb1 ex2 wb2 At Flags Kind)Ref Index !NutProof.RFIndexedView.RFIndexedView.project_fit. exact Read.
 - have Ref:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port after RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_member.
   cbn zeta in Ref. rewrite RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_source RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_root in Ref.
   rewrite(RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.recorded_left_selected choices cycle.+1 s1 _ _ History owner issue ex1 wb1 ex2 wb2 At Flags Kind)Ref Index !NutProof.RFIndexedView.RFIndexedView.project_fit. exact Read.
Qed.
Print Assumptions selected_read_from_before_indexed.
End RFOperandIndexedViewSelectedRead.
