From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFPhaseIndexedReadBridge ReferenceRFIndexedRead DUTIssueSelectedOperands EXIssueOperandSelection.
Module RFSelectedRegisterReadAgreement.
Definition first_port:=hd(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort 0%num[::]0%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports.
Lemma first_port_member:List.In first_port ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports.
Proof. left. reflexivity. Qed.
Lemma first_port_source:ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_source first_port = 21679%num.
Proof. reflexivity. Qed.
Lemma first_port_root:ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_root first_port = 20102%num.
Proof. reflexivity. Qed.
Lemma recorded_left_selected choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue ex1 wb1 ex2 wb2:
 stores owner=Some issue ->DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 ->
 Store.acc 8103%num issue=[::false] ->
 DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 issue=Store.acc 8326%num issue.
Proof.
 move=> At Flags Kind.
 have[a[b[c[d[Actual[Writer1[Writer2[Left Right]]]]]]]]:=EXIssueOperandSelection.EXIssueOperandSelection.recorded_register_operands choices k states tokens stores History owner issue At.
 destruct Flags as[E1[W1[E2 W2]]]. destruct Actual as[A1[B1[A2 B2]]].
 have SameEX:a=ex1 by congruence.
 have SameWB:b=wb1 by congruence.
 subst a b. by rewrite /DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand Kind /= (Left Kind).
Qed.
(* The old RF phase relation is an induction premise. This theorem does not
   claim that the relation holds for arbitrary preceding instruction effects. *)
Theorem same_owner_left_read choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)current_older current_inputs
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)current_older current_inputs states)
 owner issue ex1 wb1 ex2 wb2:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->stores owner=Some issue ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 ->Store.acc 8103%num issue=[::false] ->
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=Store.acc 8099%num issue ->
 exists cycle older inputs0 states0 inputs1 past_tokens past_stores,
 exists before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older inputs0 states0,
 exists after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states0 inputs1 states,
 k=cycle.+1 /\ EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states0 past_tokens past_stores /\
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true /\
 (RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before) ->
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 issue)=Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store current)).
Proof.
 move=> Slot Recorded Flags Kind Index.
 have[actual[cycle[older[inputs0[states0[inputs1[past_tokens[past_stores[before[after[At[Cycle[Past[Reset Reads]]]]]]]]]]]]]]:=RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.preceding_relation_indexed_reads choices k states tokens stores History current_older current_inputs current owner Slot.
 rewrite Recorded in At. injection At as Same. subst actual.
 exists cycle,older,inputs0,states0,inputs1,past_tokens,past_stores,before,after.
 split;first exact Cycle. split;first exact Past. split;first exact Reset.
 move=> Previous.
 have Read:=Reads Previous false Kind.
 change(Store.acc 8326%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8099%num issue)))(ActualRegisterLane.ActualRegisterLane.lane_store current))in Read.
 have Ref:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read first_port current first_port_member.
 cbn zeta in Ref. rewrite first_port_source first_port_root in Ref.
 rewrite(recorded_left_selected choices k states tokens stores History owner issue ex1 wb1 ex2 wb2 Recorded Flags Kind)Read Ref Index.
 reflexivity.
Qed.
Print Assumptions recorded_left_selected.
Print Assumptions same_owner_left_read.
End RFSelectedRegisterReadAgreement.
