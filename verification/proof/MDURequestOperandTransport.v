From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUMultiplierRequestGhost MDUInputPorts MDUMultiplierRequestLowArithmetic.
Module MDURequestOperandTransport.




Lemma forwarding_bits_unique issue ex1 wb1 ex2 wb2 ex1' wb1' ex2' wb2':
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1' wb1' ex2' wb2' ->
 ex1=ex1' /\ wb1=wb1' /\ ex2=ex2' /\ wb2=wb2'.
Proof.
 move=>[E1[W1[E2 W2]]][E1'[W1'[E2' W2']]]. repeat split;congruence.
Qed.
Lemma born_forwarding_bits choices req:MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req)(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.ex1 req)(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.wb1 req)(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.ex2 req)(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.wb2 req).
Proof.
 move=>Born. destruct Born as[k[states[tokens[stores[previous[inputs[view[History Birth]]]]]]]].
 unfold MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.birth_facts in Birth. exact(proj1(proj2(proj2(proj2(proj2 Birth))))).
Qed.
Theorem current_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req) ->
 stores(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req) ->
 Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.left req) /\
 Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.right req).
Proof.
 move=>Born Slot At.
 have[issue[ex1[wb1[ex2[wb2[Recorded[Flags[Left Right]]]]]]]]:=MDUInputPorts.MDUInputPorts.same_owner_operands choices k states tokens stores History previous inputs view(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)Slot.
 rewrite At in Recorded. injection Recorded as Equal. subst issue.
 have[E1[W1[E2 W2]]]:=forwarding_bits_unique _ _ _ _ _ _ _ _ _ Flags(born_forwarding_bits choices req Born).
 rewrite E1 W1 E2 W2 in Left,Right. exact(conj Left Right).
Qed.
Print Assumptions forwarding_bits_unique.
Print Assumptions born_forwarding_bits.
Print Assumptions current_operands.
End MDURequestOperandTransport.
