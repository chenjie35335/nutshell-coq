From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMSequentialPCBindings ReferenceMSequentialPCTypes ReferenceArchitecturalPCStep ReferenceArchitecturalPCSelection ReferencePCSequentialControl ReferencePCInstructionLength RFWriteCone SLLWArithmeticFacts.
Module ReferencePCExactNextPriority.
Module B:=ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.
Module T:=ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.
Module S:=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.
Module Q:=ReferenceArchitecturalPCSelection.ReferenceArchitecturalPCSelection.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending TE.vtyp Store.acc.
Ltac member:=cbn[B.statements List.In];tauto.
Lemma low_padded_fit word:
 low 64(zext 2(C.fit(Fuint 64)word))=low 64 word.
Proof.
 rewrite P.fit_uint_low (SLLWArithmeticFacts.SLLWArithmeticFacts.low_zext_le 64 2 (low 64 word) ltac:(by rewrite size_low)).
 exact(low_low word(leqnn 64)).
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem actual_candidate_priority:
 low 64(Store.acc 14719%num(A.lane_store view))=
 if is_zero(Store.acc 14810%num(A.lane_store view))then
 (if is_zero(Store.acc 15241%num(A.lane_store view))then
 low 64(Store.acc 15239%num(A.lane_store view))else low 64(Store.acc 15240%num(A.lane_store view)))
 else low 64(Store.acc 14812%num(A.lane_store view)).
Proof.
 have TSeq:=T.actual_types _ _ T.flow64 view 15240%num ltac:(by left).
 have TSet:=T.actual_types _ _ T.flow64 view 15239%num ltac:(right;left;reflexivity).
 have TCandidate:=T.actual_types _ _ T.flow64 view 14811%num ltac:(right;right;left;reflexivity).
 have TTrap:=T.actual_types _ _ T.flow66 view 14812%num ltac:(by left).
 have[_ Candidate]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 14811%num _ ltac:(member))Logic.eq_refl.
 rewrite P.value_mux !P.value_ref in Candidate.
 cbn[LoFirrtl.type_of_fexpr]in Candidate.
 rewrite TSeq TSet !zext0 in Candidate.
 have[_ Root]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 14719%num _ ltac:(member))Logic.eq_refl.
 rewrite P.value_mux !P.value_ref in Root.
 cbn[LoFirrtl.type_of_fexpr]in Root.
 rewrite TTrap TCandidate !zext0 in Root.
 rewrite Root P.fit_uint_low (low_low _ (erefl true:64<=66)).
 case Trap:(is_zero(Store.acc 14810%num(A.lane_store view)));last reflexivity.
 rewrite Candidate.
 case Flag:(is_zero(Store.acc 15241%num(A.lane_store view)));exact(low_padded_fit _).
Qed.
Theorem actual_next_priority:
 Store.acc 9699%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 8902%num(A.lane_store view))then
 (if is_zero(Store.acc 9772%num(A.lane_store view))then Store.acc 14718%num(A.lane_store view)else
 if is_zero(Store.acc 14810%num(A.lane_store view))then
 (if is_zero(Store.acc 15241%num(A.lane_store view))then low 64(Store.acc 15239%num(A.lane_store view))else low 64(Store.acc 15240%num(A.lane_store view)))
 else low 64(Store.acc 14812%num(A.lane_store view)))else S.reset_pc.
Proof.
 rewrite(S.actual_next view)(Q.actual_selection view)P.fit_uint_low(low_low _ (erefl true:64<=66)).
 case Reset:(is_zero(Store.acc 8902%num(A.lane_store view)));last reflexivity.
 case Idle:(is_zero(Store.acc 9772%num(A.lane_store view))).
 - exact(Q.padded_pc_low view).
 - exact actual_candidate_priority.
Qed.
End Actual.
Print Assumptions actual_next_priority.
End ReferencePCExactNextPriority.
