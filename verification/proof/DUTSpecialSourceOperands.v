From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTAdd64Cone
 DUTOperandSelectorsActual DUTOperandSelectorGeneral DUTOperandMaskedView DUTOperandOrView
 OperandFittedForwardMux DUTISUOperandOutput OperandForwardMux.
Module DUTSpecialSourceOperands.
Lemma frontier_value te store entries identifier typ word :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store entries ->
 List.In (identifier,(typ,word)) entries -> Store.acc identifier store = word.
Proof.
 intros Frontier Member.
 exact (proj2 ((proj1 (List.Forall_forall _ _) Frontier) _ Member)).
Qed.


Lemma special_mux word :
 (LoCircuit.LoCircuit.fit (Fuint 64) (orB (LoCircuit.LoCircuit.fit (Fuint 64) (orB (LoCircuit.LoCircuit.fit (Fuint 64) (orB (low 64 word) (zeros 64))) (zeros 64))) (zeros 64))) = low 64 word.
Proof.
 rewrite !dut_fit_uint_low.
 rewrite (operand_or_zero_right _ _ (size_low _ _)) (@low_low _ 64 64 (leqnn 64)).
 rewrite (operand_or_zero_right _ _ (size_low _ _)) (@low_low _ 64 64 (leqnn 64)).
 rewrite (operand_or_zero_right _ _ (size_low _ _)) (@low_low _ 64 64 (leqnn 64)). reflexivity.
Qed.
Theorem left_special_operand {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8103%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] ->
 Store.acc (46007%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (46181%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (8326%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = low 64 (Store.acc (46143%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Kind EX WB.
 destruct (DUTOperandSelectorsActual.DUTOperandSelectorsActual.actual_selectors view)
   as [kind1 [ex1 [wb1 [kind2 [ex2 [wb2 [Left [Right [S0 [S1 [S2 [S3 [S4 S5]]]]]]]]]]]]].
 have K1 : Store.acc (8103%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::kind1].
 { apply (frontier_value _ _ _ (8103%num) (Fuint 1) [::kind1] Left).
   cbn [DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.left_frontier List.In]; tauto. }
 have E1 : Store.acc (46007%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::ex1].
 { apply (frontier_value _ _ _ (46007%num) (Fuint 1) [::ex1] Left).
   cbn [DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.left_frontier List.In]; tauto. }
 have W1 : Store.acc (46181%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::wb1].
 { apply (frontier_value _ _ _ (46181%num) (Fuint 1) [::wb1] Left).
   cbn [DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.left_frontier List.In]; tauto. }
 have K2 : Store.acc (8102%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::kind2].
 { apply (frontier_value _ _ _ (8102%num) (Fuint 1) [::kind2] Right).
   cbn [DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.right_frontier List.In]; tauto. }
 have E2 : Store.acc (46006%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::ex2].
 { apply (frontier_value _ _ _ (46006%num) (Fuint 1) [::ex2] Right).
   cbn [DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.right_frontier List.In]; tauto. }
 have W2 : Store.acc (46130%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::wb2].
 { apply (frontier_value _ _ _ (46130%num) (Fuint 1) [::wb2] Right).
   cbn [DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.right_frontier List.In]; tauto. }
 rewrite K1 in Kind. injection Kind as KindEqual. subst kind1.
 rewrite E1 in EX. injection EX as EXEqual. subst ex1.
 rewrite W1 in WB. injection WB as WBEqual. subst wb1.
 cbn in S0, S1, S2.
 have M0:=masked_46139_in_view choices phase previous inputs states view true S0.
 have M1:=masked_46138_in_view choices phase previous inputs states view false E1.
 have M2:=masked_46136_in_view choices phase previous inputs states view false S1.
 have M3:=masked_46134_in_view choices phase previous inputs states view false S2.
 rewrite (isu_output_8326_in_view choices phase previous inputs states view) (or_46011_in_view choices phase previous inputs states view) (or_46135_in_view choices phase previous inputs states view) (or_46137_in_view choices phase previous inputs states view) M0 M1 M2 M3.
 cbn [operand_mask64]. rewrite special_mux dut_fit_uint_low. exact (@low_low _ 64 64 (leqnn 64)).
Qed.
Print Assumptions left_special_operand.
Theorem right_special_operand {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8102%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] ->
 Store.acc (46006%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (46130%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (8325%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = low 64 (Store.acc (8088%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Kind EX WB.
 destruct (DUTOperandSelectorsActual.DUTOperandSelectorsActual.actual_selectors view)
   as [kind1 [ex1 [wb1 [kind2 [ex2 [wb2 [Left [Right [S0 [S1 [S2 [S3 [S4 S5]]]]]]]]]]]]].
 have K1 : Store.acc (8103%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::kind1].
 { apply (frontier_value _ _ _ (8103%num) (Fuint 1) [::kind1] Left).
   cbn [DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.left_frontier List.In]; tauto. }
 have E1 : Store.acc (46007%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::ex1].
 { apply (frontier_value _ _ _ (46007%num) (Fuint 1) [::ex1] Left).
   cbn [DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.left_frontier List.In]; tauto. }
 have W1 : Store.acc (46181%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::wb1].
 { apply (frontier_value _ _ _ (46181%num) (Fuint 1) [::wb1] Left).
   cbn [DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.left_frontier List.In]; tauto. }
 have K2 : Store.acc (8102%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::kind2].
 { apply (frontier_value _ _ _ (8102%num) (Fuint 1) [::kind2] Right).
   cbn [DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.right_frontier List.In]; tauto. }
 have E2 : Store.acc (46006%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::ex2].
 { apply (frontier_value _ _ _ (46006%num) (Fuint 1) [::ex2] Right).
   cbn [DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.right_frontier List.In]; tauto. }
 have W2 : Store.acc (46130%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::wb2].
 { apply (frontier_value _ _ _ (46130%num) (Fuint 1) [::wb2] Right).
   cbn [DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.right_frontier List.In]; tauto. }
 rewrite K2 in Kind. injection Kind as KindEqual. subst kind2.
 rewrite E2 in EX. injection EX as EXEqual. subst ex2.
 rewrite W2 in WB. injection WB as WBEqual. subst wb2.
 cbn in S3, S4, S5.
 have M0:=masked_46089_in_view choices phase previous inputs states view true S3.
 have M1:=masked_46088_in_view choices phase previous inputs states view false E2.
 have M2:=masked_46086_in_view choices phase previous inputs states view false S4.
 have M3:=masked_46084_in_view choices phase previous inputs states view false S5.
 rewrite (isu_output_8325_in_view choices phase previous inputs states view) (or_46010_in_view choices phase previous inputs states view) (or_46085_in_view choices phase previous inputs states view) (or_46087_in_view choices phase previous inputs states view) M0 M1 M2 M3.
 cbn [operand_mask64]. rewrite special_mux dut_fit_uint_low. exact (@low_low _ 64 64 (leqnn 64)).
Qed.
Print Assumptions right_special_operand.
End DUTSpecialSourceOperands.
