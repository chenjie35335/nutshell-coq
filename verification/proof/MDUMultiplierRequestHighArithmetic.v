From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUMultiplierRequestProduct DUTMULHighInputLookup MULHighModeArithmetic DUTMULHighResultFacts DUTMULHighResult MUL64Arithmetic ParameterizedRFTransitionCone.
Module MDUMultiplierRequestHighArithmetic.






Definition left req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.ex1 req)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.wb1 req)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req).
Definition right req:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.ex2 req)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.wb2 req)(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req).



Theorem born_product choices req op:
 NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req ->Store.acc 41547%num(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.launch req)=from_nat 7(NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.tag op) ->
 extract 127 64(NutProof.MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.product req)=NutProof.MULHighModeArithmetic.MULHighModeArithmetic.calculate op(left req)(right req).
Proof.
 move=>Born Function.
 destruct Born as[k[states[tokens[stores[previous[inputs[view[History Birth]]]]]]]].
 unfold NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.birth_facts in Birth. destruct Birth as[Cycle[Launch[Slot[At[Flags[Accepted[Left Right]]]]]]].
 rewrite Launch in Function,Left,Right.
 have[PL PR]:=NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.actual_inputs view op Function.
 have LS:=NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.source_width view false. have RS:=NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.source_width view true.
 have LW:size(NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.encode(NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.left_signed op)(Store.acc 41549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))= 65.
 { destruct op;cbn[NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.left_signed NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.encode];by rewrite ?size_sext ?size_zext LS. }
 have RW:size(NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.encode(NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.right_signed op)(Store.acc 41548%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))= 65.
 { destruct op;cbn[NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.right_signed NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.encode];by rewrite ?size_sext ?size_zext RS. }
 rewrite /NutProof.MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.product /NutProof.MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.input Launch PL PR(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 65 _ LW)(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 65 _ RW)
 (@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LW)(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RW).
 have EncLeft:forall word,NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.encode(NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.left_signed op)word=NutProof.MULHighModeArithmetic.MULHighModeArithmetic.left op word by destruct op;reflexivity.
 have EncRight:forall word,NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.encode(NutProof.DUTMULHighInputLookup.DUTMULHighInputLookup.right_signed op)word=NutProof.MULHighModeArithmetic.MULHighModeArithmetic.right op word by destruct op;reflexivity.
 rewrite EncLeft EncRight(NutProof.MULHighModeArithmetic.MULHighModeArithmetic.encoded_high op _ _ LS RS)Left Right.
 destruct op;rewrite /NutProof.MULHighModeArithmetic.MULHighModeArithmetic.calculate /MULHighArithmetic.MULHighArithmetic.signed64 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (Logic.eq_refl true:64<=64));reflexivity.
Qed.
Theorem actual_output_product choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists req,k=(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.birth_cycle req).+4 /\ NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req /\ stores(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)=Some(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req) /\
 (forall op,Store.acc 41547%num(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.launch req)=from_nat 7(NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.tag op) ->extract 127 64(Store.acc 44441%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MULHighModeArithmetic.MULHighModeArithmetic.calculate op(left req)(right req)).
Proof.
 move=>History Active. have[req[Age[Born[At Product]]]]:=NutProof.MDUMultiplierRequestProduct.MDUMultiplierRequestProduct.actual_output_product choices k states tokens stores previous inputs view History Active.
 exists req. split;first exact Age. split;first exact Born. split;first exact At.
 move=>op Function. rewrite Product NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 130 _ Logic.eq_refl).
 exact(born_product choices req op Born Function).
Qed.
Theorem actual_selected_product choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists req,k=(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.birth_cycle req).+4 /\ NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req /\ stores(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)=Some(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req) /\
 (forall op,Store.acc 41547%num(NutProof.MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.launch req)=from_nat 7(NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.tag op) ->Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.tag op) ->
 Store.acc 41693%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.MULHighModeArithmetic.MULHighModeArithmetic.calculate op(left req)(right req)).
Proof.
 move=>History Active. have[req[Age[Born[At Product]]]]:=actual_output_product choices k states tokens stores previous inputs view History Active.
 exists req. split;first exact Age. split;first exact Born. split;first exact At.
 move=>op Launch Current. rewrite(DUTMULHighResult.DUTMULHighResult.actual_result view op Current). exact(Product op Launch).
Qed.
Print Assumptions actual_selected_product.
Print Assumptions born_product.
Print Assumptions actual_output_product.
End MDUMultiplierRequestHighArithmetic.
