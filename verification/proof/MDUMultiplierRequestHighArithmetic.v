From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUMultiplierRequestProduct DUTMULHighInputLookup MULHighModeArithmetic DUTMULHighResultFacts DUTMULHighResult MUL64Arithmetic ParameterizedRFTransitionCone.
Module MDUMultiplierRequestHighArithmetic.
Module R:=MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.
Module G:=MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.
Module A:=MUL64Arithmetic.MUL64Arithmetic.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition left req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false(G.ex1 req)(G.wb1 req)(G.issue req).
Definition right req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true(G.ex2 req)(G.wb2 req)(G.issue req).
Module I:=DUTMULHighInputLookup.DUTMULHighInputLookup.
Module M:=MULHighModeArithmetic.MULHighModeArithmetic.
Module H:=DUTMULHighResultFacts.DUTMULHighResultFacts.
Theorem born_product choices req op:
 G.born choices req ->Store.acc 41547%num(G.launch req)=from_nat 7(H.tag op) ->
 extract 127 64(R.product req)=M.calculate op(left req)(right req).
Proof.
 move=>Born Function.
 destruct Born as[k[states[tokens[stores[previous[inputs[view[History Birth]]]]]]]].
 unfold G.birth_facts in Birth. destruct Birth as[Cycle[Launch[Slot[At[Flags[Accepted[Left Right]]]]]]].
 rewrite Launch in Function,Left,Right.
 have[PL PR]:=I.actual_inputs view op Function.
 have LS:=I.source_width view false. have RS:=I.source_width view true.
 have LW:size(I.encode(I.left_signed op)(Store.acc 41549%num(L.lane_store view)))= 65.
 { destruct op;cbn[I.left_signed I.encode];by rewrite ?size_sext ?size_zext LS. }
 have RW:size(I.encode(I.right_signed op)(Store.acc 41548%num(L.lane_store view)))= 65.
 { destruct op;cbn[I.right_signed I.encode];by rewrite ?size_sext ?size_zext RS. }
 rewrite /R.product /R.input Launch PL PR(P.fit_at_width 65 _ LW)(P.fit_at_width 65 _ RW)
 (@A.signed_fit_exact _ _ LW)(@A.signed_fit_exact _ _ RW).
 have EncLeft:forall word,I.encode(I.left_signed op)word=M.left op word by destruct op;reflexivity.
 have EncRight:forall word,I.encode(I.right_signed op)word=M.right op word by destruct op;reflexivity.
 rewrite EncLeft EncRight(M.encoded_high op _ _ LS RS)Left Right.
 destruct op;rewrite /M.calculate /MULHighArithmetic.MULHighArithmetic.signed64 !P.fit_uint_low !(low_low _ (Logic.eq_refl true:64<=64));reflexivity.
Qed.
Theorem actual_output_product choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(L.lane_store view))=false ->
 exists req,k=(G.birth_cycle req).+4 /\ G.born choices req /\ stores(G.request_owner req)=Some(G.issue req) /\
 (forall op,Store.acc 41547%num(G.launch req)=from_nat 7(H.tag op) ->extract 127 64(Store.acc 44441%num(L.lane_store view))=M.calculate op(left req)(right req)).
Proof.
 move=>History Active. have[req[Age[Born[At Product]]]]:=R.actual_output_product choices k states tokens stores previous inputs view History Active.
 exists req. split;first exact Age. split;first exact Born. split;first exact At.
 move=>op Function. rewrite Product P.fit_uint_low
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 130 _ Logic.eq_refl).
 exact(born_product choices req op Born Function).
Qed.
Theorem actual_selected_product choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(L.lane_store view))=false ->
 exists req,k=(G.birth_cycle req).+4 /\ G.born choices req /\ stores(G.request_owner req)=Some(G.issue req) /\
 (forall op,Store.acc 41547%num(G.launch req)=from_nat 7(H.tag op) ->Store.acc 41547%num(L.lane_store view)=from_nat 7(H.tag op) ->
 Store.acc 41693%num(L.lane_store view)=M.calculate op(left req)(right req)).
Proof.
 move=>History Active. have[req[Age[Born[At Product]]]]:=actual_output_product choices k states tokens stores previous inputs view History Active.
 exists req. split;first exact Age. split;first exact Born. split;first exact At.
 move=>op Launch Current. rewrite(DUTMULHighResult.DUTMULHighResult.actual_result view op Current). exact(Product op Launch).
Qed.
Print Assumptions actual_selected_product.
Print Assumptions born_product.
Print Assumptions actual_output_product.
End MDUMultiplierRequestHighArithmetic.
