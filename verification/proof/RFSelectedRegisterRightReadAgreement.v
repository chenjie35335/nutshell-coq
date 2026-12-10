From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFPhaseIndexedReadBridge ReferenceRFIndexedRead DUTIssueSelectedOperands EXIssueOperandSelection.
Module RFSelectedRegisterRightReadAgreement.
Definition second_port:=nth(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort 0%num[::]0%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports 1.
Lemma second_port_member:List.In second_port ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports.
Proof. right;left;reflexivity. Qed.
Lemma second_port_source:ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_source second_port = 36247%num.
Proof. reflexivity. Qed.
Lemma second_port_root:ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_root second_port = 22466%num.
Proof. reflexivity. Qed.
Lemma recorded_right_selected choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue ex1 wb1 ex2 wb2:
 stores owner=Some issue ->DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 ->
 Store.acc 8102%num issue=[::false] ->
 DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue=Store.acc 8325%num issue.
Proof.
 move=> At Flags Kind.
 have[a[b[c[d[Actual[Writer1[Writer2[Left Right]]]]]]]]:=EXIssueOperandSelection.EXIssueOperandSelection.recorded_register_operands choices k states tokens stores History owner issue At.
 destruct Flags as[E1[W1[E2 W2]]]. destruct Actual as[A1[B1[A2 B2]]].
 have SameEX:c=ex2 by congruence.
 have SameWB:d=wb2 by congruence.
 subst c d. by rewrite /DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand Kind /= (Right Kind).
Qed.
(* The old RF phase relation is an induction premise. This theorem does not
   claim that the relation holds for arbitrary preceding instruction effects. *)
Theorem same_owner_right_read choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)current_older current_inputs
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)current_older current_inputs states)
 owner issue ex1 wb1 ex2 wb2:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->stores owner=Some issue ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 ->Store.acc 8102%num issue=[::false] ->
 Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=Store.acc 8098%num issue ->
 exists cycle older inputs0 states0 inputs1 past_tokens past_stores,
 exists before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older inputs0 states0,
 exists after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states0 inputs1 states,
 k=cycle.+1 /\ EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states0 past_tokens past_stores /\
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true /\
 (RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before) ->
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue)=Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store current)).
Proof.
 move=> Slot Recorded Flags Kind Index.
 have[actual[cycle[older[inputs0[states0[inputs1[past_tokens[past_stores[before[after[At[Cycle[Past[Reset Reads]]]]]]]]]]]]]]:=RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.preceding_relation_indexed_reads choices k states tokens stores History current_older current_inputs current owner Slot.
 rewrite Recorded in At. injection At as Same. subst actual.
 exists cycle,older,inputs0,states0,inputs1,past_tokens,past_stores,before,after.
 split;first exact Cycle. split;first exact Past. split;first exact Reset.
 move=> Previous.
 have Read:=Reads Previous true Kind.
 change(Store.acc 8325%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8098%num issue)))(ActualRegisterLane.ActualRegisterLane.lane_store current))in Read.
 have Ref:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read second_port current second_port_member.
 cbn zeta in Ref. rewrite second_port_source second_port_root in Ref.
 rewrite(recorded_right_selected choices k states tokens stores History owner issue ex1 wb1 ex2 wb2 Recorded Flags Kind)Read Ref Index.
 reflexivity.
Qed.
Print Assumptions recorded_right_selected.
Print Assumptions same_owner_right_read.
End RFSelectedRegisterRightReadAgreement.
