From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerRequestGhost MDUDividerRequestOwner MDUInputPorts MDURequestOperandTransport.
Module MDUDividerOperandTransport.

Definition left req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false(MDUDividerRequestGhost.MDUDividerRequestGhost.ex1 req)(MDUDividerRequestGhost.MDUDividerRequestGhost.wb1 req)(MDUDividerRequestGhost.MDUDividerRequestGhost.issue req).
Definition right req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true(MDUDividerRequestGhost.MDUDividerRequestGhost.ex2 req)(MDUDividerRequestGhost.MDUDividerRequestGhost.wb2 req)(MDUDividerRequestGhost.MDUDividerRequestGhost.issue req).


Lemma born_forwarding_bits choices req:MDUDividerRequestGhost.MDUDividerRequestGhost.born choices req ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits(MDUDividerRequestGhost.MDUDividerRequestGhost.issue req)(MDUDividerRequestGhost.MDUDividerRequestGhost.ex1 req)(MDUDividerRequestGhost.MDUDividerRequestGhost.wb1 req)(MDUDividerRequestGhost.MDUDividerRequestGhost.ex2 req)(MDUDividerRequestGhost.MDUDividerRequestGhost.wb2 req).
Proof.
 move=>Born. destruct Born as[k[states[tokens[stores[previous[inputs[view[History Birth]]]]]]]].
 unfold MDUDividerRequestGhost.MDUDividerRequestGhost.birth_facts in Birth. exact(proj1(proj2(proj2(proj2(proj2 Birth))))).
Qed.
Theorem current_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.born choices req ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(MDUDividerRequestGhost.MDUDividerRequestGhost.request_owner req) ->
 stores(MDUDividerRequestGhost.MDUDividerRequestGhost.request_owner req)=Some(MDUDividerRequestGhost.MDUDividerRequestGhost.issue req) ->
 Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(left req) /\
 Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(right req).
Proof.
 move=>Born Slot At.
 have[issue[ex1[wb1[ex2[wb2[Recorded[Flags[Left Right]]]]]]]]:=MDUInputPorts.MDUInputPorts.same_owner_operands choices k states tokens stores History previous inputs view(MDUDividerRequestGhost.MDUDividerRequestGhost.request_owner req)Slot.
 rewrite At in Recorded. injection Recorded as Equal. subst issue.
 have[E1[W1[E2 W2]]]:=MDURequestOperandTransport.MDURequestOperandTransport.forwarding_bits_unique _ _ _ _ _ _ _ _ _ Flags(born_forwarding_bits choices req Born).
 rewrite E1 W1 E2 W2 in Left,Right. exact(conj Left Right).
Qed.

Theorem same_receipt_operands choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(left req) /\
 Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(right req).
Proof.
 move=>Ghost Current.
 have History:=MDUDividerRequestGhost.MDUDividerRequestGhost.projects choices k states tokens stores current Ghost.
 have[Born At]:=MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores current Ghost req Current.
 have[Slot Rest]:=MDUDividerRequestOwner.MDUDividerRequestOwner.history_owner choices k states tokens stores current Ghost previous inputs view req Current.
 exact(current_operands choices k states tokens stores History previous inputs view req Born Slot At).
Qed.
Theorem same_launch_operands choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 41549%num(MDUDividerRequestGhost.MDUDividerRequestGhost.launch req) /\
 Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 41548%num(MDUDividerRequestGhost.MDUDividerRequestGhost.launch req).
Proof.
 move=>Ghost Current.
 have[Left Right]:=same_receipt_operands choices k states tokens stores current previous inputs view req Ghost Current.
 have[Born _]:=MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[vv[History Facts]]]]]]]].
 destruct Facts as[Cycle[Launch[Slot[At[Flags[Active[LaunchLeft LaunchRight]]]]]]].
 by rewrite Left Right LaunchLeft LaunchRight.
Qed.
Print Assumptions same_launch_operands.
Print Assumptions same_receipt_operands.
Print Assumptions born_forwarding_bits.
Print Assumptions current_operands.
End MDUDividerOperandTransport.
