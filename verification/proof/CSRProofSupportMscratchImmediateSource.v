From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRProofSupportMscratchSimulation CSRProofSupportMscratchEncodedZero CSRReferenceSourceIndex CSRInstructionMaskTransport CSRRegisterSourceKindDecode ReferenceInstructionNormalization ReferenceCSRNop ReferenceMscratchBranches MscratchWDataImmediate MscratchInstructionFields ParameterizedRFTransitionCone CSRResetBubbles WBUInstructionContract GeneralCommitObservation.
Module CSRProofSupportMscratchImmediateSource.
Definition operations:seq nat:=[::5;6;7].
Lemma leaf_not_old op : List.In op operations -> CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.reference_leaf op<>14660%num.
Proof. unfold operations. intros [E|[E|[E|False]]];try contradiction;subst op;discriminate. Qed.
Lemma no_csr_choice store :
 Store.acc 15276%num store=[::false] -> Store.acc 16207%num store=[::false] -> Store.acc 17133%num store=[::false] ->
 Store.acc 18066%num store=[::false] -> Store.acc 18992%num store=[::false] -> Store.acc 19917%num store=[::false] ->
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store= 14660%num.
Proof.
 move=> G1 G2 G3 G4 G5 G6.
 rewrite /ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice /ReferenceMscratchBranches.ReferenceMscratchBranches.choice_10198 /ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14573.
 case: (is_zero(Store.acc 9772%num store));first reflexivity.
 by rewrite /ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14661 G1 /ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15319 G2 /ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16250 G3 /ReferenceMscratchBranches.ReferenceMscratchBranches.choice_17176 G4 /ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18109 G5 /ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19035 G6.
Qed.
Lemma selected_normalizes_raw {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store view in
 List.In op operations -> ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store=CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.reference_leaf op ->
 is_zero(Store.acc 9772%num store)=false /\ Store.acc 14936%num store=Store.acc 9773%num store.
Proof.
 move=> store Class Selected.
 have Different:=leaf_not_old op Class.
 have Valid:is_zero(Store.acc 9772%num store)=false.
 { case Invalid:(is_zero(Store.acc 9772%num store));last reflexivity.
   have Old:ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store= 14660%num.
   { by rewrite /ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice /ReferenceMscratchBranches.ReferenceMscratchBranches.choice_10198 /ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14573 Invalid. }
   rewrite Old in Selected. exfalso. exact (Different (Logic.eq_sym Selected)). }
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view. cbn zeta in Decode. fold store in Decode. rewrite Valid in Decode.
 case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked store) in Decode.
 - have [G1 [G2 [G3 [G4 [G5 G6]]]]]:=ReferenceCSRNop.ReferenceCSRNop.actual_nop_guards view Decode.
   have Old:=no_csr_choice store G1 G2 G3 G4 G5 G6. rewrite Old in Selected. exfalso. exact (Different (Logic.eq_sym Selected)).
 - exact (conj Valid Decode).
Qed.
Theorem actual_compatible {choices dut_phase dut_previous dut_inputs dut_states reference_phase reference_previous reference_inputs reference_states}
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices dut_phase dut_previous dut_inputs dut_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices reference_phase reference_previous reference_inputs reference_states) op :
 List.In op operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)) ->
 Store.acc 9773%num (ActualRegisterLane.ActualRegisterLane.lane_store reference)=MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)) ->
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice (ActualRegisterLane.ActualRegisterLane.lane_store reference)=CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.reference_leaf op ->
 CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.operand_compatible op (ActualRegisterLane.ActualRegisterLane.lane_store dut) (ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=> Class Pattern Raw Selected.
 have [Valid Decode]:=selected_normalizes_raw reference op Class Selected.
 have Six:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations.
 { unfold operations in Class. destruct Class as [E|[E|[E|False]]];try contradiction;subst op;unfold CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations.
   - do 3 right;left;reflexivity.
   - do 4 right;left;reflexivity.
   - do 5 right;left;reflexivity. }
 have RPattern:CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 14936%num (ActualRegisterLane.ActualRegisterLane.lane_store reference)).
 { rewrite Decode Raw. exact (proj2 (CSRInstructionMaskTransport.CSRInstructionMaskTransport.checker_pattern op _) Pattern). }
 have Index:=CSRReferenceSourceIndex.CSRReferenceSourceIndex.actual_csr_index reference op Six RPattern.
 rewrite Valid Decode Raw (MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 19 15 (Logic.eq_refl true)) in Index.
 have Source:Store.acc 44069%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)=zext 59 (Store.acc 21679%num (ActualRegisterLane.ActualRegisterLane.lane_store reference)).
 { rewrite Index (MscratchWDataImmediate.MscratchWDataImmediate.actual_zimm dut) (CSRProofSupportMscratchEncodedZero.CSRProofSupportMscratchEncodedZero.actual_instruction_zimm_field dut).
   by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /extract (low_low _ (Logic.eq_refl true : 20<=64)). }
 unfold operations in Class. destruct Class as [E|[E|[E|False]]];try contradiction;subst op;exact Source.
Qed.
Print Assumptions selected_normalizes_raw.
Print Assumptions actual_compatible.
End CSRProofSupportMscratchImmediateSource.
