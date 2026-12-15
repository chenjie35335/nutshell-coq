From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceBranchExceptionBindings ReferenceImmediateMuxSemantics ParameterizedRFTransitionCone ActualRegisterLane.
Module ReferenceMemoryAlignmentFailureClause.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma false_alignment_clause sink flag later:
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)sink
 (@Emux VarOrder.T(@Eref VarOrder.T flag)(@Eref VarOrder.T later)(@Econst VarOrder.T(Fuint 1)[::true])) ->
 TE.vtyp later(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 is_zero(Store.acc flag(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Equation LaterType Failure.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Equation Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LaterType Failure in Value.
 exact Value.
Qed.
Theorem failed_32143:
 is_zero(Store.acc 32143%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 32107%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Failure. apply(false_alignment_clause 32107%num 32143%num 32175%num).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(258,119)32107%num _ Logic.eq_refl Logic.eq_refl).
 - apply NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;cbn[NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields List.In];tauto.
 - exact Failure.
Qed.
Theorem failed_31784:
 is_zero(Store.acc 31784%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 31748%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Failure. apply(false_alignment_clause 31748%num 31784%num 31816%num).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(262,37)31748%num _ Logic.eq_refl Logic.eq_refl).
 - apply NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;cbn[NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields List.In];tauto.
 - exact Failure.
Qed.
Theorem failed_31123:
 is_zero(Store.acc 31123%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 31087%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Failure. apply(false_alignment_clause 31087%num 31123%num 31155%num).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(268,72)31087%num _ Logic.eq_refl Logic.eq_refl).
 - apply NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;cbn[NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields List.In];tauto.
 - exact Failure.
Qed.
Theorem failed_28806:
 is_zero(Store.acc 28806%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 28770%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Failure. apply(false_alignment_clause 28770%num 28806%num 28838%num).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(288,64)28770%num _ Logic.eq_refl Logic.eq_refl).
 - apply NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;cbn[NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields List.In];tauto.
 - exact Failure.
Qed.
Theorem failed_28449:
 is_zero(Store.acc 28449%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 28413%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Failure. apply(false_alignment_clause 28413%num 28449%num 28481%num).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(291,108)28413%num _ Logic.eq_refl Logic.eq_refl).
 - apply NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;cbn[NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields List.In];tauto.
 - exact Failure.
Qed.
Theorem failed_30587:
 is_zero(Store.acc 30587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 30551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Failure. apply(false_alignment_clause 30551%num 30587%num 30588%num).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(273,118)30551%num _ Logic.eq_refl Logic.eq_refl).
 - apply NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;cbn[NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields List.In];tauto.
 - exact Failure.
Qed.
Theorem failed_30338:
 is_zero(Store.acc 30338%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 30302%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Failure. apply(false_alignment_clause 30302%num 30338%num 30339%num).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,54)30302%num _ Logic.eq_refl Logic.eq_refl).
 - apply NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;cbn[NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields List.In];tauto.
 - exact Failure.
Qed.
Theorem failed_28138:
 is_zero(Store.acc 28138%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 28102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Failure. apply(false_alignment_clause 28102%num 28138%num 28139%num).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(294,106)28102%num _ Logic.eq_refl Logic.eq_refl).
 - apply NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;cbn[NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields List.In];tauto.
 - exact Failure.
Qed.
End Actual.
End ReferenceMemoryAlignmentFailureClause.
Print Assumptions ReferenceMemoryAlignmentFailureClause.failed_32143.
Print Assumptions ReferenceMemoryAlignmentFailureClause.failed_31784.
Print Assumptions ReferenceMemoryAlignmentFailureClause.failed_31123.
Print Assumptions ReferenceMemoryAlignmentFailureClause.failed_28806.
Print Assumptions ReferenceMemoryAlignmentFailureClause.failed_28449.
Print Assumptions ReferenceMemoryAlignmentFailureClause.failed_30587.
Print Assumptions ReferenceMemoryAlignmentFailureClause.failed_30338.
Print Assumptions ReferenceMemoryAlignmentFailureClause.failed_28138.
