From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUMultiplierRequestProduct DUTMULInputLookup DUTMULResult MUL64Arithmetic ParameterizedRFTransitionCone.
Module MDUMultiplierRequestLowArithmetic.
Module R:=MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.
Module G:=MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.
Module A:=MUL64Arithmetic.MUL64Arithmetic.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition left req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false(G.ex1 req)(G.wb1 req)(G.issue req).
Definition right req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true(G.ex2 req)(G.wb2 req)(G.issue req).
Lemma port_product req:
 low 64(R.product req)=A.calculate(Store.acc 44400%num(G.launch req))(Store.acc 44398%num(G.launch req)).
Proof.
 have Width:forall side,size(R.input side req)= 65 by move=>side;rewrite /R.input P.fit_uint_low size_low.
 rewrite /R.product !(A.signed_fit_exact _ _ (Width _)) (A.signed_product_low64 _ _ (Width _) (Width _)).
 by rewrite /A.calculate /R.input !P.fit_uint_low !(low_low _ (Logic.eq_refl true:64<=65)).
Qed.
Theorem born_product choices req:
 G.born choices req ->Store.acc 41547%num(G.launch req)=from_nat 7 0 ->
 low 64(R.product req)=A.calculate(left req)(right req).
Proof.
 move=>Born Function.
 destruct Born as[k[states[tokens[stores[previous[inputs[view[History Birth]]]]]]]].
 unfold G.birth_facts in Birth. destruct Birth as[Cycle[Launch[Slot[At[Flags[Accepted[Left Right]]]]]]].
 rewrite Launch in Function,Left,Right.
 have[PL PR]:=DUTMULInputLookup.DUTMULInputLookup.actual_inputs view Function.
 rewrite port_product /A.calculate Launch PL PR Left Right !P.fit_uint_low !(low_low _ (Logic.eq_refl true:64<=64)). reflexivity.
Qed.
Theorem actual_output_product choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(L.lane_store view))=false ->
 exists req,k=(G.birth_cycle req).+4 /\ G.born choices req /\ stores(G.request_owner req)=Some(G.issue req) /\
 (Store.acc 41547%num(G.launch req)=from_nat 7 0 ->low 64(Store.acc 44441%num(L.lane_store view))=A.calculate(left req)(right req)).
Proof.
 move=>History Active. have[req[Age[Born[At Product]]]]:=R.actual_output_product choices k states tokens stores previous inputs view History Active.
 exists req. split;first exact Age. split;first exact Born. split;first exact At.
 move=>Function. rewrite Product P.fit_uint_low (low_low _ (Logic.eq_refl true:64<=130)). exact(born_product choices req Born Function).
Qed.
Theorem actual_selected_product choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(L.lane_store view))=false ->
 exists req,k=(G.birth_cycle req).+4 /\ G.born choices req /\ stores(G.request_owner req)=Some(G.issue req) /\
 (Store.acc 41547%num(G.launch req)=from_nat 7 0 ->Store.acc 41547%num(L.lane_store view)=from_nat 7 0 ->
 Store.acc 41693%num(L.lane_store view)=A.calculate(left req)(right req)).
Proof.
 move=>History Active. have[req[Age[Born[At Product]]]]:=actual_output_product choices k states tokens stores previous inputs view History Active.
 exists req. split;first exact Age. split;first exact Born. split;first exact At.
 move=>Launch Current. rewrite(DUTMULResult.DUTMULResult.actual_result view Current). exact(Product Launch).
Qed.
Print Assumptions actual_selected_product.
Print Assumptions born_product.
Print Assumptions actual_output_product.
End MDUMultiplierRequestLowArithmetic.
