From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUMultiplierRequestProduct MDUMultiplierRequestLowArithmetic DUTMULWInputLookup DUTMULWResult MULW64Arithmetic Word32SignExtensionFacts MUL64Arithmetic ParameterizedRFTransitionCone.
Module MDUMultiplierRequestWordArithmetic.






Definition left req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.ex1 req)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.wb1 req)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req).
Definition right req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.ex2 req)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.wb2 req)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req).


Theorem born_product choices req:
 NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req ->Store.acc 41547%num(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.launch req)=from_nat 7 8 ->
 NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(NutProof.MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.product req)=NutProof.MULW64Arithmetic.MULW64Arithmetic.calculate(left req)(right req).
Proof.
 move=>Born Function.
 destruct Born as[k[states[tokens[stores[previous[inputs[view[History Birth]]]]]]]].
 unfold NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.birth_facts in Birth. destruct Birth as[Cycle[Launch[Slot[At[Flags[Accepted[Left Right]]]]]]].
 rewrite Launch in Function,Left,Right.
 have[PL PR]:=DUTMULWInputLookup.DUTMULWInputLookup.actual_inputs view Function.
 have Product:=MDUMultiplierRequestLowArithmetic.MDUMultiplierRequestLowArithmetic.port_product req.
 rewrite /NutProof.MUL64Arithmetic.MUL64Arithmetic.calculate Launch PL PR Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (Logic.eq_refl true:64<=64))in Product.
 change(low 64(NutProof.MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.product req)=NutProof.MUL64Arithmetic.MUL64Arithmetic.calculate(left req)(right req))in Product.
 rewrite /NutProof.MULW64Arithmetic.MULW64Arithmetic.calculate -Product /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (low_low _ (Logic.eq_refl true:32<=64)). reflexivity.
Qed.
Theorem actual_output_product choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists req,k=(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.birth_cycle req).+4 /\ NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req /\ stores(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)=Some(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req) /\
 (Store.acc 41547%num(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.launch req)=from_nat 7 8 ->NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 44441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MULW64Arithmetic.MULW64Arithmetic.calculate(left req)(right req)).
Proof.
 move=>History Active. have[req[Age[Born[At Product]]]]:=NutProof.MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.actual_output_product choices k states tokens stores previous inputs view History Active.
 exists req. split;first exact Age. split;first exact Born. split;first exact At.
 move=>Function. rewrite Product /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (Logic.eq_refl true:32<=130)). exact(born_product choices req Born Function).
Qed.
Theorem actual_selected_product choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists req,k=(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.birth_cycle req).+4 /\ NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req /\ stores(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)=Some(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req) /\
 (Store.acc 41547%num(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.launch req)=from_nat 7 8 ->Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 8 ->
 Store.acc 41693%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.MULW64Arithmetic.MULW64Arithmetic.calculate(left req)(right req)).
Proof.
 move=>History Active. have[req[Age[Born[At Product]]]]:=actual_output_product choices k states tokens stores previous inputs view History Active.
 exists req. split;first exact Age. split;first exact Born. split;first exact At.
 move=>Launch Current. rewrite(DUTMULWResult.DUTMULWResult.actual_result view Current). exact(Product Launch).
Qed.
Print Assumptions born_product.
Print Assumptions actual_output_product.
Print Assumptions actual_selected_product.
End MDUMultiplierRequestWordArithmetic.
