From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require DUTIBFAlignedWords DUTIBFInputTypes DUTFrontendAssumeSnapshot ReferenceImmediateMuxSemantics.
Module DUTIBFAlignedAssume.
Definition output_body := @Eprim_unop VarOrder.T(Upad 64)(@Eref VarOrder.T 51300%num).
Lemma output_filter : (47213%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)=false.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma output_pending : List.In (@Sfcnct VarOrder.T 47213%num output_body)(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 have Member:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (77,124)(erefl true).
 change(List.In (@Sfcnct VarOrder.T 47213%num output_body)lo_module_0_stmts)in Member.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split;first exact Member.
 change (~~(47213%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)=true). rewrite output_filter. reflexivity.
Qed.
Definition padded word := LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.eunop_op(Upad 64)(Fuint 32)word).
Lemma padded_accepted : all(fun word=>DUTFrontendAssumeSnapshot.DUTFrontendAssumeSnapshot.accepted_word(low 32(padded(DUTIBFAlignedWords.DUTIBFAlignedWords.half false word))) && DUTFrontendAssumeSnapshot.DUTFrontendAssumeSnapshot.accepted_word(low 32(padded(DUTIBFAlignedWords.DUTIBFAlignedWords.half true word))))DUTIBFAlignedWords.DUTIBFAlignedWords.lines=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Theorem original_aligned_line {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) upper word :
 List.In word DUTIBFAlignedWords.DUTIBFAlignedWords.lines ->
 Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3(if upper then 4 else 0) ->
 is_zero(Store.acc 51531%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 lo_assume_frontend_assume_100 choices phase states.
Proof.
 move=> Member Word Offset Normal.
 have [SelectedType [Selected Accepted]]:=DUTIBFAlignedWords.DUTIBFAlignedWords.selected_half view upper word Member Word Offset.
 have LeftType:=DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51530%num(Fuint 32)(or_intror(or_intror(or_introl(erefl _)))).
 have Mux:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (76,4)51528%num 51531%num 51530%num 51529%num 32 32(erefl _)(erefl true)LeftType SelectedType(erefl 32)(erefl 32)Normal.
 have Width:size(DUTIBFAlignedWords.DUTIBFAlignedWords.half upper word)=32.
 { destruct upper;[exact(size_extract _ _ _)|exact(size_low _ _)]. }
 rewrite Selected (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)in Mux.
 have [MuxType _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,4)51528%num(@Emux VarOrder.T(@Eref VarOrder.T 51531%num)(@Eref VarOrder.T 51530%num)(@Eref VarOrder.T 51529%num))(erefl _)(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in MuxType. rewrite LeftType SelectedType in MuxType.
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,5)51300%num(@Eref VarOrder.T 51528%num)(erefl _)(erefl true).
 have [SourceType Source]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 51300%num _ Eq(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in SourceType,Source. rewrite MuxType in SourceType,Source.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Mux (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)in Source.
 have [output[Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 47213%num output_body output_pending.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value output_body choices phase [::](LoFormalExpr.LoFormalExpr.ConnectionBody 47213%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
 have Equal:=Some_inj Value. subst output.
 have OutputType:=DUTIBFInputTypes.DUTIBFInputTypes.field_type view 47213%num(Fuint 64)(or_intror(or_intror(or_intror(or_introl(erefl _))))).
 rewrite OutputType in Sink.
 change(Store.acc 47213%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.eunop_op(Upad 64)(TE.vtyp 51300%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 51300%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Sink.
 rewrite SourceType Source in Sink.
 apply(DUTFrontendAssumeSnapshot.DUTFrontendAssumeSnapshot.original_accepted_word view). rewrite Sink.
 have /andP[A0 A1]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ padded_accepted Member.
 destruct upper;assumption.
Qed.
Print Assumptions original_aligned_line.
End DUTIBFAlignedAssume.
