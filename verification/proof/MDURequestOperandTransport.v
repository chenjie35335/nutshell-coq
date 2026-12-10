From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUMultiplierRequestGhost MDUInputPorts MDUMultiplierRequestLowArithmetic.
Module MDURequestOperandTransport.
Module G:=MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.
Module A:=MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Lemma forwarding_bits_unique issue ex1 wb1 ex2 wb2 ex1' wb1' ex2' wb2':
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1' wb1' ex2' wb2' ->
 ex1=ex1' /\ wb1=wb1' /\ ex2=ex2' /\ wb2=wb2'.
Proof.
 move=>[E1[W1[E2 W2]]][E1'[W1'[E2' W2']]]. repeat split;congruence.
Qed.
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
 Store.acc 41549%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(A.left req) /\
 Store.acc 41548%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(A.right req).
Proof.
 move=>Born Slot At.
 have[issue[ex1[wb1[ex2[wb2[Recorded[Flags[Left Right]]]]]]]]:=MDUInputPorts.MDUInputPorts.same_owner_operands choices k states tokens stores History previous inputs view(G.request_owner req)Slot.
 rewrite At in Recorded. injection Recorded as Equal. subst issue.
 have[E1[W1[E2 W2]]]:=forwarding_bits_unique _ _ _ _ _ _ _ _ _ Flags(born_forwarding_bits choices req Born).
 rewrite E1 W1 E2 W2 in Left,Right. exact(conj Left Right).
Qed.
Print Assumptions forwarding_bits_unique.
Print Assumptions born_forwarding_bits.
Print Assumptions current_operands.
End MDURequestOperandTransport.
