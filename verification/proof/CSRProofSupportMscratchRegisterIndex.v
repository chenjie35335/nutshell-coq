From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRProofSupportMscratchCapturedIssue CSRProofSupportMscratchEncodedZero CSRRegisterSourceKindRoute CSRRegisterSourceKindActual CSRRegisterSourceKindDecode DUTRawRegisterSource DUTRawSourceKinds MscratchInstructionFields ParameterizedRFTransitionCone CSRProofSupportMscratchSimulation CSRProofSupportMscratchSelectedAddress CSRProofSupportMscratchImmediateSource CSRReferenceSourceIndex CSRInstructionMaskTransport ReferenceInstructionNormalization ReferenceCSRNop ReferenceMscratchBranches CSRResetBubbles WBUInstructionContract GeneralCommitObservation.
Module CSRProofSupportMscratchRegisterIndex.
Theorem same_history_issue_fields choices cycle states tokens stores previous inputs
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle) previous inputs states) owner op :
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 Store.acc 41539%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 op ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)) ->
 exists issue,
 stores owner=Some issue /\ EXFunctionIssueWitness.EXFunctionIssueWitness.issue_event choices owner issue /\
 Store.acc 8103%num issue=[::false] /\
 Store.acc 8099%num issue=extract 19 15 (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)).
Proof.
 move=> History Owner Class Operation Pattern.
 have [issue [enqueue [second [source [At [Issue [Earlier [Capture [Word [Function [Kind Index]]]]]]]]]]]:=
 CSRProofSupportMscratchCapturedIssue.CSRProofSupportMscratchCapturedIssue.same_history_captured_source choices cycle states tokens stores previous inputs dut owner History Owner.
 rewrite Word in Pattern. apply (proj1 (CSRProofSupportMscratchEncodedZero.CSRProofSupportMscratchEncodedZero.pattern_fit op _)) in Pattern.
 rewrite Operation in Function.
 destruct Capture as [older [samples [past [prior [capture [Prefix [Same [position [Position Event]]]]]]]]]. subst source.
 have FunctionSource:LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.input_id second) (ActualRegisterLane.ActualRegisterLane.lane_store capture))=from_nat 7 op by symmetry;exact Function.
 rewrite (CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function capture second) in FunctionSource.
 have PatternSource:CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store capture)) by exact Pattern.
 have [ActualKind ActualIndex]:=CSRRegisterSourceKindActual.CSRRegisterSourceKindActual.actual_source_fields capture op second Class FunctionSource PatternSource.
 rewrite ActualKind in Kind. rewrite ActualIndex in Index.
 exists issue. split;first exact At. split;first exact Issue. split;first exact Kind.
 rewrite Index Word /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word
 (MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 19 15 (Logic.eq_refl true)).
 exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 19 15 _)).
Qed.
Lemma selected_normalizes_raw {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store view in
 List.In op CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.operations ->
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store=CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.reference_leaf op ->
 is_zero(Store.acc 9772%num store)=false /\ Store.acc 14936%num store=Store.acc 9773%num store.
Proof.
 move=> store Class Selected. have Different:=CSRProofSupportMscratchSelectedAddress.CSRProofSupportMscratchSelectedAddress.leaf_not_old op Class.
 have Valid:is_zero(Store.acc 9772%num store)=false.
 { case Invalid:(is_zero(Store.acc 9772%num store));last reflexivity.
   have Old:ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store= 14660%num by rewrite /ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice /ReferenceMscratchBranches.ReferenceMscratchBranches.choice_10198 /ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14573 Invalid.
   rewrite Old in Selected. exfalso. exact (Different (Logic.eq_sym Selected)). }
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view. cbn zeta in Decode. fold store in Decode. rewrite Valid in Decode.
 case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked store) in Decode.
 - have [G1 [G2 [G3 [G4 [G5 G6]]]]]:=ReferenceCSRNop.ReferenceCSRNop.actual_nop_guards view Decode.
   have Old:=CSRProofSupportMscratchImmediateSource.CSRProofSupportMscratchImmediateSource.no_csr_choice store G1 G2 G3 G4 G5 G6. rewrite Old in Selected. exfalso. exact (Different (Logic.eq_sym Selected)).
 - exact (conj Valid Decode).
Qed.
Theorem three_view_reference_index choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) op :
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)) ->
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice (ActualRegisterLane.ActualRegisterLane.lane_store reference)=CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.reference_leaf op ->
 Store.acc 21679%num (ActualRegisterLane.ActualRegisterLane.lane_store reference)=extract 19 15 (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)).
Proof.
 move=> Class Pattern Selected.
 have [Valid Decode]:=selected_normalizes_raw reference op Class Selected.
 have Formula:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 dut middle reference.
 have Consume:is_zero(Store.acc 8256%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
 { case Gate:(is_zero(Store.acc 8256%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)));last reflexivity.
   rewrite Gate /= ?andbF in Formula. rewrite Formula in Valid. discriminate Valid. }
 have WB:=WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views choices p0 p1 older i0 s0 i1 s1 dut middle Consume.
 have Raw:=GeneralCommitObservation.reference_instruction_two_views_general choices p1 p2 s0 i1 s1 i2 s2 middle reference. rewrite WB in Raw.
 have Transport:Store.acc 9773%num (ActualRegisterLane.ActualRegisterLane.lane_store reference)=MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)).
 { unfold MscratchInstructionFields.MscratchInstructionFields.checker_expression. rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Raw |- *. exact Raw. }
 have RPattern:CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 14936%num (ActualRegisterLane.ActualRegisterLane.lane_store reference)).
 { rewrite Decode Transport. exact (proj2 (CSRInstructionMaskTransport.CSRInstructionMaskTransport.checker_pattern op _) Pattern). }
 rewrite (CSRReferenceSourceIndex.CSRReferenceSourceIndex.actual_csr_index reference op Class RPattern) Valid Decode Transport
 (MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 19 15 (Logic.eq_refl true)).
 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /extract (low_low _ (Logic.eq_refl true : 20<=64)).
Qed.
Theorem same_history_reference_issue_index choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle) previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle.+1) states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle.+2) middle_states reference_inputs reference_states) owner op :
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 Store.acc 41539%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 op ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)) ->
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice (ActualRegisterLane.ActualRegisterLane.lane_store reference)=CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.reference_leaf op ->
 exists issue, stores owner=Some issue /\ EXFunctionIssueWitness.EXFunctionIssueWitness.issue_event choices owner issue /\
 Store.acc 8103%num issue=[::false] /\ Store.acc 8099%num issue=Store.acc 21679%num (ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=> History Owner Class Operation Pattern Selected.
 have [issue [At [Issue [Kind Index]]]]:=same_history_issue_fields choices cycle states tokens stores previous inputs dut owner op History Owner Class Operation Pattern.
 exists issue. split;first exact At. split;first exact Issue. split;first exact Kind.
 rewrite Index. symmetry. exact (three_view_reference_index choices _ _ _ _ _ _ _ _ _ _ dut middle reference op Class Pattern Selected).
Qed.
Print Assumptions same_history_issue_fields.
Print Assumptions same_history_reference_issue_index.
End CSRProofSupportMscratchRegisterIndex.
