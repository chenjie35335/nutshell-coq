From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerRequestGhost MDUDividerRequestOwner MDUInputPorts MDURequestOperandTransport.
Module MDUDividerOperandTransport.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Definition left req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false(G.ex1 req)(G.wb1 req)(G.issue req).
Definition right req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true(G.ex2 req)(G.wb2 req)(G.issue req).
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Lemma born_forwarding_bits choices req:G.born choices req ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits(G.issue req)(G.ex1 req)(G.wb1 req)(G.ex2 req)(G.wb2 req).
Proof.
 move=>Born. destruct Born as[k[states[tokens[stores[previous[inputs[view[History Birth]]]]]]]].
 unfold G.birth_facts in Birth. exact(proj1(proj2(proj2(proj2(proj2 Birth))))).
Qed.
Theorem current_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.born choices req ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(G.request_owner req) ->
 stores(G.request_owner req)=Some(G.issue req) ->
 Store.acc 41549%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(left req) /\
 Store.acc 41548%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(right req).
Proof.
 move=>Born Slot At.
 have[issue[ex1[wb1[ex2[wb2[Recorded[Flags[Left Right]]]]]]]]:=MDUInputPorts.MDUInputPorts.same_owner_operands choices k states tokens stores History previous inputs view(G.request_owner req)Slot.
 rewrite At in Recorded. injection Recorded as Equal. subst issue.
 have[E1[W1[E2 W2]]]:=MDURequestOperandTransport.MDURequestOperandTransport.forwarding_bits_unique _ _ _ _ _ _ _ _ _ Flags(born_forwarding_bits choices req Born).
 rewrite E1 W1 E2 W2 in Left,Right. exact(conj Left Right).
Qed.

Theorem same_receipt_operands choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41549%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(left req) /\
 Store.acc 41548%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(right req).
Proof.
 move=>Ghost Current.
 have History:=G.projects choices k states tokens stores current Ghost.
 have[Born At]:=G.history_sources choices k states tokens stores current Ghost req Current.
 have[Slot Rest]:=MDUDividerRequestOwner.MDUDividerRequestOwner.history_owner choices k states tokens stores current Ghost previous inputs view req Current.
 exact(current_operands choices k states tokens stores History previous inputs view req Born Slot At).
Qed.
Theorem same_launch_operands choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41549%num(L.lane_store view)=Store.acc 41549%num(G.launch req) /\
 Store.acc 41548%num(L.lane_store view)=Store.acc 41548%num(G.launch req).
Proof.
 move=>Ghost Current.
 have[Left Right]:=same_receipt_operands choices k states tokens stores current previous inputs view req Ghost Current.
 have[Born _]:=G.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[vv[History Facts]]]]]]]].
 destruct Facts as[Cycle[Launch[Slot[At[Flags[Active[LaunchLeft LaunchRight]]]]]]].
 by rewrite Left Right LaunchLeft LaunchRight.
Qed.
Print Assumptions same_launch_operands.
Print Assumptions same_receipt_operands.
Print Assumptions born_forwarding_bits.
Print Assumptions current_operands.
End MDUDividerOperandTransport.
