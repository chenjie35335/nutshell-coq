From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTAdd64Cone
 DUTRFIndexedRead DUTRFIndexedReadCore DUTOperandSelectorsActual
 DUTOperandSelectorGeneral DUTOperandMaskedView DUTOperandOrView
 OperandFittedForwardMux DUTISUOperandOutput DUTIssueALUOperands
 ALUWritebackPipelineContracts.
Module DUTRFForwardedOperands.
Definition bank_value right store :=
 let index := to_nat (Store.acc (DUTRFIndexedReadCore.DUTRFIndexedReadCore.read_index right) store) in
 if index == 0 then zeros 64 else LoCircuit.LoCircuit.fit (Fuint 64)
   (Store.acc (DUTRFIndexedReadCore.DUTRFIndexedReadCore.bank_register index) store).
Definition forwarded ex wb store right :=
 low 64 (if ex then Store.acc (8017%num) store
   else if wb then Store.acc (8025%num) store else bank_value right store).
Definition forwarding_bits store ex1 wb1 ex2 wb2 : Prop :=
 Store.acc (46007%num) store = [::ex1] /\
 Store.acc (46181%num) store = [::wb1] /\
 Store.acc (46006%num) store = [::ex2] /\
 Store.acc (46130%num) store = [::wb2].
Lemma frontier_value te store entries identifier typ word :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store entries ->
 List.In (identifier,(typ,word)) entries -> Store.acc identifier store = word.
Proof.
 intros Frontier Member.
 exact (proj2 ((proj1 (List.Forall_forall _ _) Frontier) _ Member)).
Qed.

(* The four forwarding bits come from this actual view. Register-source
   branches are selected by the actual source-kind fields; no fixed source
   register numbers or caller-provided selector frontier remain. *)
Theorem actual_register_source_operands choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists ex1 wb1 ex2 wb2,
 forwarding_bits (ActualRegisterLane.ActualRegisterLane.lane_store view) ex1 wb1 ex2 wb2 /\
 (Store.acc (8103%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
  Store.acc (8326%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) =
    forwarded ex1 wb1 (ActualRegisterLane.ActualRegisterLane.lane_store view) false) /\
 (Store.acc (8102%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
  Store.acc (8325%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) =
    forwarded ex2 wb2 (ActualRegisterLane.ActualRegisterLane.lane_store view) true).
Proof.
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
 exists ex1,wb1,ex2,wb2. split.
 - exact (conj E1 (conj W1 (conj E2 W2))).
 - split.
   + intro RegisterKind. rewrite K1 in RegisterKind. injection RegisterKind as KindEqual. subst kind1.
     cbn in S0, S2.
     have M0 := masked_46139_in_view choices phase previous inputs states view false S0.
     have M1 := masked_46138_in_view choices phase previous inputs states view ex1 E1.
     have M2 := masked_46136_in_view choices phase previous inputs states view (wb1 && ~~ex1) S1.
     have M3 := masked_46134_in_view choices phase previous inputs states view (~~ex1 && ~~wb1) S2.
     have Forward : Store.acc (46011%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) =
       low 64 (if ex1 then Store.acc (8017%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)
         else if wb1 then Store.acc (8025%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)
         else Store.acc (46140%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
     { rewrite (or_46011_in_view choices phase previous inputs states view)
         (or_46135_in_view choices phase previous inputs states view)
         (or_46137_in_view choices phase previous inputs states view) M0 M1 M2 M3.
       exact (operand_fitted_forward_mux ex1 wb1 _ _ _). }
     have Bank := DUTRFIndexedRead.DUTRFIndexedRead.actual_gated_bank_read choices phase previous inputs states view false.
     change (Store.acc (46140%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = bank_value false (ActualRegisterLane.ActualRegisterLane.lane_store view)) in Bank.
     unfold forwarded.
     rewrite (isu_output_8326_in_view choices phase previous inputs states view) Forward Bank dut_fit_uint_low.
     exact (@low_low _ 64 64 (leqnn 64)).
   + intro RegisterKind. rewrite K2 in RegisterKind. injection RegisterKind as KindEqual. subst kind2.
     cbn in S3, S5.
     have M0 := masked_46089_in_view choices phase previous inputs states view false S3.
     have M1 := masked_46088_in_view choices phase previous inputs states view ex2 E2.
     have M2 := masked_46086_in_view choices phase previous inputs states view (wb2 && ~~ex2) S4.
     have M3 := masked_46084_in_view choices phase previous inputs states view (~~ex2 && ~~wb2) S5.
     have Forward : Store.acc (46010%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) =
       low 64 (if ex2 then Store.acc (8017%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)
         else if wb2 then Store.acc (8025%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)
         else Store.acc (46090%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
     { rewrite (or_46010_in_view choices phase previous inputs states view)
         (or_46085_in_view choices phase previous inputs states view)
         (or_46087_in_view choices phase previous inputs states view) M0 M1 M2 M3.
       exact (operand_fitted_forward_mux ex2 wb2 _ _ _). }
     have Bank := DUTRFIndexedRead.DUTRFIndexedRead.actual_gated_bank_read choices phase previous inputs states view true.
     change (Store.acc (46090%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = bank_value true (ActualRegisterLane.ActualRegisterLane.lane_store view)) in Bank.
     unfold forwarded.
     rewrite (isu_output_8325_in_view choices phase previous inputs states view) Forward Bank dut_fit_uint_low.
     exact (@low_low _ 64 64 (leqnn 64)).
Qed.

Theorem captured_register_source_operands choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store before)) = false ->
 exists ex1 wb1 ex2 wb2,
 forwarding_bits (ActualRegisterLane.ActualRegisterLane.lane_store before) ex1 wb1 ex2 wb2 /\
 (Store.acc (8103%num) (ActualRegisterLane.ActualRegisterLane.lane_store before) = [::false] ->
  Store.acc (41619%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) =
   forwarded ex1 wb1 (ActualRegisterLane.ActualRegisterLane.lane_store before) false) /\
 (Store.acc (8102%num) (ActualRegisterLane.ActualRegisterLane.lane_store before) = [::false] ->
  Store.acc (41618%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) =
   forwarded ex2 wb2 (ActualRegisterLane.ActualRegisterLane.lane_store before) true).
Proof.
 intro Capture.
 destruct (actual_register_source_operands choices p0 older i0 s0 before)
   as [ex1 [wb1 [ex2 [wb2 [Bits [Left Right]]]]]].
 exists ex1,wb1,ex2,wb2. split; first exact Bits. split.
 - intro Kind.
   rewrite (issue_left_alu_two_views choices p0 p1 older i0 s0 i1 s1 before after Capture) (Left Kind).
   unfold forwarded. rewrite dut_fit_uint_low. exact (@low_low _ 64 64 (leqnn 64)).
 - intro Kind.
   rewrite (issue_right_alu_two_views choices p0 p1 older i0 s0 i1 s1 before after Capture) (Right Kind).
   unfold forwarded. rewrite dut_fit_uint_low. exact (@low_low _ 64 64 (leqnn 64)).
Qed.
Print Assumptions actual_register_source_operands.
Print Assumptions captured_register_source_operands.
End DUTRFForwardedOperands.
