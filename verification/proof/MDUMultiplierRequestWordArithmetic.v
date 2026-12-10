From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUMultiplierRequestProduct MDUMultiplierRequestLowArithmetic DUTMULWInputLookup DUTMULWResult MULW64Arithmetic Word32SignExtensionFacts MUL64Arithmetic ParameterizedRFTransitionCone.
Module MDUMultiplierRequestWordArithmetic.
Module R:=MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.
Module G:=MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.
Module A:=MUL64Arithmetic.MUL64Arithmetic.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition left req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false(G.ex1 req)(G.wb1 req)(G.issue req).
Definition right req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true(G.ex2 req)(G.wb2 req)(G.issue req).
Module W:=Word32SignExtensionFacts.Word32SignExtensionFacts.
Module M:=MULW64Arithmetic.MULW64Arithmetic.
Theorem born_product choices req:
 G.born choices req ->Store.acc 41547%num(G.launch req)=from_nat 7 8 ->
 W.calculate(R.product req)=M.calculate(left req)(right req).
Proof.
 move=>Born Function.
 destruct Born as[k[states[tokens[stores[previous[inputs[view[History Birth]]]]]]]].
 unfold G.birth_facts in Birth. destruct Birth as[Cycle[Launch[Slot[At[Flags[Accepted[Left Right]]]]]]].
 rewrite Launch in Function,Left,Right.
 have[PL PR]:=DUTMULWInputLookup.DUTMULWInputLookup.actual_inputs view Function.
 have Product:=MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.port_product req.
 rewrite /A.calculate Launch PL PR Left Right !P.fit_uint_low !(low_low _ (Logic.eq_refl true:64<=64))in Product.
 change(low 64(R.product req)=A.calculate(left req)(right req))in Product.
 rewrite /M.calculate -Product /W.calculate (low_low _ (Logic.eq_refl true:32<=64)). reflexivity.
Qed.
Theorem actual_output_product choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(L.lane_store view))=false ->
 exists req,k=(G.birth_cycle req).+4 /\ G.born choices req /\ stores(G.request_owner req)=Some(G.issue req) /\
 (Store.acc 41547%num(G.launch req)=from_nat 7 8 ->W.calculate(Store.acc 44441%num(L.lane_store view))=M.calculate(left req)(right req)).
Proof.
 move=>History Active. have[req[Age[Born[At Product]]]]:=R.actual_output_product choices k states tokens stores previous inputs view History Active.
 exists req. split;first exact Age. split;first exact Born. split;first exact At.
 move=>Function. rewrite Product /W.calculate P.fit_uint_low (low_low _ (Logic.eq_refl true:32<=130)). exact(born_product choices req Born Function).
Qed.
Theorem actual_selected_product choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(L.lane_store view))=false ->
 exists req,k=(G.birth_cycle req).+4 /\ G.born choices req /\ stores(G.request_owner req)=Some(G.issue req) /\
 (Store.acc 41547%num(G.launch req)=from_nat 7 8 ->Store.acc 41547%num(L.lane_store view)=from_nat 7 8 ->
 Store.acc 41693%num(L.lane_store view)=M.calculate(left req)(right req)).
Proof.
 move=>History Active. have[req[Age[Born[At Product]]]]:=actual_output_product choices k states tokens stores previous inputs view History Active.
 exists req. split;first exact Age. split;first exact Born. split;first exact At.
 move=>Launch Current. rewrite(DUTMULWResult.DUTMULWResult.actual_result view Current). exact(Product Launch).
Qed.
Print Assumptions born_product.
Print Assumptions actual_output_product.
Print Assumptions actual_selected_product.
End MDUMultiplierRequestWordArithmetic.
