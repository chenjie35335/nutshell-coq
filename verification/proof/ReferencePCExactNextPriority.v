From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMSequentialPCBindings ReferenceMSequentialPCTypes ReferenceArchitecturalPCStep ReferenceArchitecturalPCSelection ReferencePCSequentialControl ReferencePCInstructionLength RFWriteCone SLLWArithmeticFacts.
Module ReferencePCExactNextPriority.








Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=cbn[NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.statements List.In];tauto.
Lemma low_padded_fit word:
 low 64(zext 2(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word))=low 64 word.
Proof.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (SLLWArithmeticFacts.SLLWArithmeticFacts.low_zext_le 64 2 (low 64 word) ltac:(by rewrite size_low)).
 exact(low_low word(leqnn 64)).
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_candidate_priority:
 low 64(Store.acc 14719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 if is_zero(Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 (if is_zero(Store.acc 15241%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 low 64(Store.acc 15239%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64(Store.acc 15240%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
 else low 64(Store.acc 14812%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have TSeq:=NutProof.ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types _ _ NutProof.ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.flow64 view 15240%num ltac:(by left).
 have TSet:=NutProof.ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types _ _ NutProof.ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.flow64 view 15239%num ltac:(right;left;reflexivity).
 have TCandidate:=NutProof.ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types _ _ NutProof.ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.flow64 view 14811%num ltac:(right;right;left;reflexivity).
 have TTrap:=NutProof.ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types _ _ NutProof.ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.flow66 view 14812%num ltac:(by left).
 have[_ Candidate]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.actual_node view 14811%num _ ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Candidate.
 cbn[LoFirrtl.type_of_fexpr]in Candidate.
 rewrite TSeq TSet !zext0 in Candidate.
 have[_ Root]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.actual_node view 14719%num _ ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Root.
 cbn[LoFirrtl.type_of_fexpr]in Root.
 rewrite TTrap TCandidate !zext0 in Root.
 rewrite Root NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (erefl true:64<=66)).
 case Trap:(is_zero(Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 rewrite Candidate.
 case Flag:(is_zero(Store.acc 15241%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact(low_padded_fit _).
Qed.
Theorem actual_next_priority:
 Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 (if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else
 if is_zero(Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 (if is_zero(Store.acc 15241%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then low 64(Store.acc 15239%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64(Store.acc 15240%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
 else low 64(Store.acc 14812%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))else NutProof.ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 rewrite(NutProof.ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.actual_next view)(NutProof.ReferenceArchitecturalPCSelection.ReferenceArchitecturalPCSelection.actual_selection view)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:64<=66)).
 case Reset:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 case Idle:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - exact(NutProof.ReferenceArchitecturalPCSelection.ReferenceArchitecturalPCSelection.padded_pc_low view).
 - exact actual_candidate_priority.
Qed.
End Actual.
Print Assumptions actual_next_priority.
End ReferencePCExactNextPriority.
