From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ActualBooleanAndFactors CRegisterAddSourceTags ReferenceImmediateMuxSemantics ReferenceSLLWGuardExclusion ReferenceRFStandardSourceLeaves.
Module CRegisterAddReferenceFactors.






Definition guard op:VarOrder.T:=match op with NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>25755%num|NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CADD=>25679%num end.
Definition compare op:VarOrder.T:=match op with NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>40470%num|NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CADD=>40477%num end.
Definition partner op:VarOrder.T:=match op with NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>40469%num|NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CADD=>40476%num end.
Definition rd_compare op:VarOrder.T:=match op with NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>40472%num|NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CADD=>40479%num end.
Definition rs_compare op:VarOrder.T:=match op with NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>40471%num|NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CADD=>40478%num end.
Definition rd_field op:VarOrder.T:=match op with NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>40474%num|NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CADD=>40481%num end.
Definition rs_field op:VarOrder.T:=match op with NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>40473%num|NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CADD=>40480%num end.
Definition row op:=match op with NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25755|NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CADD=>NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25679 end.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma outer_equation op:
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(guard op)(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T(compare op))(@Eref VarOrder.T(partner op))).
Proof. destruct op.
 - exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,124)25755%num _ Logic.eq_refl Logic.eq_refl).
 - exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,113)25679%num _ Logic.eq_refl Logic.eq_refl).
Qed.
Lemma inner_equation op:
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(partner op)(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T(rd_compare op))(@Eref VarOrder.T(rs_compare op))).
Proof. destruct op.
 - exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,123)40469%num _ Logic.eq_refl Logic.eq_refl).
 - exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,112)40476%num _ Logic.eq_refl Logic.eq_refl).
Qed.
Lemma compare_type op:TE.vtyp(compare op)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. destruct op.
 - have N:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,118)40470%num _ Logic.eq_refl Logic.eq_refl.
   have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl. exact T.
 - have N:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,107)40477%num _ Logic.eq_refl Logic.eq_refl.
   have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl. exact T.
Qed.
Lemma rd_compare_type op:TE.vtyp(rd_compare op)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. destruct op.
 - have N:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,120)40472%num _ Logic.eq_refl Logic.eq_refl.
   have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl. exact T.
 - have N:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,109)40479%num _ Logic.eq_refl Logic.eq_refl.
   have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl. exact T.
Qed.
Lemma rs_compare_type op:TE.vtyp(rs_compare op)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. destruct op.
 - have N:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,122)40471%num _ Logic.eq_refl Logic.eq_refl.
   have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl. exact T.
 - have N:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,111)40478%num _ Logic.eq_refl Logic.eq_refl.
   have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl. exact T.
Qed.
Lemma partner_type op:TE.vtyp(partner op)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (inner_equation op)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. by rewrite rd_compare_type rs_compare_type in T.
Qed.
Theorem selected_factors op:
 is_zero(Store.acc(guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc(compare op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc(rd_compare op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc(rs_compare op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Selected. have[Mask Both]:=ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view _ _ _ (compare_type op)(partner_type op)(outer_equation op)Selected.
 have[RD RS]:=ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view _ _ _ (rd_compare_type op)(rs_compare_type op)(inner_equation op)Both.
 exact(conj Mask(conj RD RS)).
Qed.
End Actual.
End CRegisterAddReferenceFactors.
