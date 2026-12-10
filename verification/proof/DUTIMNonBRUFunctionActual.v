From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTBitwiseFunctionSelection CSRRegisterSourceKindRoute DUTIMNonBRUFunctionTables DUTIMNormalFU3Tables DUTIMNormalFU3Matches DUTIMCSRMaskExclusion FrontendIMInstructionDomain DUTRawRegisterIndex DecoderMaskDisjoint DecoderMaskProjection ParameterizedRFTransitionCone.
Module DUTIMNonBRUFunctionActual.
Module Q:=DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.
Module Old:=DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.
Module PC:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module E:=DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.
Module B:=DUTClassMaskConditions.DUTClassMaskConditions.
Module T:=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.
Module R:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module RB:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Local Opaque NutCoreModel.lo_module_0_stmts C.pending C.type_env TE.vtyp Store.acc.
Local Opaque B.entries0 B.entries1 T.table G.im_rows RB.all_rows.
Lemma non_system_original r:List.In r Q.rows ->List.In r G.im_rows.
Proof. exact(@E.filtered_member RB.mask_row (fun r=>~~PC.is_bru(R.literal32 r))G.im_rows r). Qed.
Lemma fu3_entry_original e:List.In e Q.entries ->List.In e(B.entries false).
Proof. exact(@E.filtered_member B.entry(fun e=>B.condition_node e\in Q.guards)(B.entries false)e). Qed.
Lemma disjoint_match r e word:
 List.In r Q.rows ->List.In e Q.entries ->
 R.literal32 r=andB(low 32 word)(R.mask32 r) ->B.matches e word=false.
Proof.
 move=>Member Entry Pattern.
 have Row:=proj1(List.Forall_forall _ _)G.members r(non_system_original r Member).
 have[Width _]:=proj1(List.Forall_forall _ _)R.padded r Row.
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Q.disjoint Member.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table Entry.
 case Selected:(B.matches e word);last reflexivity.
 move/eqP:Selected=>Selected.
 change(Old.literal64 e=C.fit(Fuint 64)(andB word(Old.mask64 e)))in Selected.
 have Other:=f_equal(low 32)Selected.
 rewrite P.fit_uint_low(low_low _ (Logic.eq_refl true:32<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB in Other.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(R.mask32 r)(low 32(Old.mask64 e))(size_low _ _)Width(size_low _ _).
 rewrite -Pattern -Other in Cross. by rewrite Cross eqxx in Different.
Qed.
Lemma matches_fit64 e word:B.matches e(C.fit(Fuint 64)word)=B.matches e word.
Proof.
 unfold B.matches. rewrite !P.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 by rewrite(low_low _ (Logic.eq_refl true:64<=64)).
Qed.
Theorem actual_normal{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.im_word(Store.acc 3388%num(A.lane_store view)) ->
 PC.is_bru(Store.acc 3388%num(A.lane_store view))=false ->
 nth false(DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952(A.lane_store view))4=false.
Proof.
 move=>[r[IM Pattern0]]NonBRU. have Pattern:=esym Pattern0.
 have Mask:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Q.opcode_masks IM.
 move/eqP:Mask=>Mask.
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 7(low 32(Store.acc 3388%num(A.lane_store view)))(R.mask32 r)(R.literal32 r)Mask Pattern0.
 rewrite(low_low _(erefl true:7<=32))in Low.
 have NonRow:PC.is_bru(R.literal32 r)=false.
 { unfold PC.is_bru,PC.is_branch,PC.is_jal,PC.is_jalr,PC.opcode in NonBRU|-*. by rewrite -Low. }
 have Member:List.In r Q.rows.
 { apply List.filter_In. split;first exact IM. by rewrite NonRow. }
 apply Q.value_49952_clear. move=>guard InGuard.
 have Cover:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Q.coverage InGuard.
 have[e[Entry Same]]:=@E.has_list_exists B.entry(fun e=>B.condition_node e==guard)Q.entries Cover.
 move/eqP:Same=>Same.
 have Raw:=DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view.
 have RawPattern:R.literal32 r=andB(low 32(C.fit(Fuint 64)(Store.acc 48390%num(A.lane_store view))))(R.mask32 r)by rewrite -Raw.
 have Zero:=disjoint_match r e _ Member Entry RawPattern.
 have Actual:=B.actual_condition view false e(fu3_entry_original e Entry).
 change(Store.acc(B.condition_node e)(A.lane_store view)=[::B.matches e(Store.acc 48390%num(A.lane_store view))])in Actual.
 rewrite -matches_fit64 Zero Same in Actual. by rewrite Actual.
Qed.
Theorem actual_input{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.im_word(Store.acc 3388%num(A.lane_store view)) ->
 PC.is_bru(Store.acc 3388%num(A.lane_store view))=false ->
 nth false(C.fit(Fuint 7)(Store.acc 3346%num(A.lane_store view)))4=false.
Proof.
 move=>IM NonBRU. have BaseBit:=actual_normal view IM NonBRU.
 have[BaseType[BaseSize BaseExpr]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49952 view.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ BaseSize)in BaseExpr.
 have Not88:(Store.acc 49952%num(A.lane_store view)==from_nat 7 88)=false.
 { apply/eqP=>Same. rewrite -BaseExpr Same in BaseBit. discriminate BaseBit. }
 have Not90:(Store.acc 49952%num(A.lane_store view)==from_nat 7 90)=false.
 { apply/eqP=>Same. rewrite -BaseExpr Same in BaseBit. discriminate BaseBit. }
 have E50008:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 6 (50008%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 1) [:: true]))) Logic.eq_refl Logic.eq_refl.
 have E50007:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 7 (50007%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have E50006:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 8 (50006%num) ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50008%num)) (@Eref VarOrder.T (50007%num)))) Logic.eq_refl Logic.eq_refl.
 have E50005:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 9 (50005%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49952%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; true; true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have E50004:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 10 (50004%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (50006%num)) (@Eref VarOrder.T (50005%num)))) Logic.eq_refl Logic.eq_refl.
 have E49994:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 11 (49994%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49952%num)) (@Econst VarOrder.T (Fuint 7) [:: false; true; false; true; true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have Compare88:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.equal_right_node choices phase [::] _ _ (50005%num)(49952%num) 7(from_nat 7 88) Logic.eq_refl BaseSize BaseType E50005.
 have Compare90:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.equal_right_node choices phase [::] _ _ (49994%num)(49952%num) 7(from_nat 7 90) Logic.eq_refl BaseSize BaseType E49994.
 rewrite Not88 in Compare88. rewrite Not90 in Compare90.
 have [T08 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50008 Logic.eq_refl.
 have [T07 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50007 Logic.eq_refl.
 have [T06 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50006 Logic.eq_refl.
 have [T05 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50005 Logic.eq_refl.
 change(TE.vtyp(50008%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T08.
 change(TE.vtyp(50007%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T07.
 change(TE.vtyp(50005%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T05.
 cbn[LoFirrtl.type_of_fexpr] in T06. rewrite T08 T07 in T06.
 have [_ Band]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50004 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Band. cbn[LoFirrtl.type_of_fexpr] in Band. rewrite T06 T05 in Band.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Band.
 cbn[LoFirrtl.ebinop_op] in Band. rewrite !zext0 in Band.
 change(Store.acc(50004%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc(50006%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc(50005%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Band.
 rewrite Compare88 UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB andbF in Band.
 have [_ [FinalSize Final]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 view.
 rewrite (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FinalSize) /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49990 Compare90 /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49992 Band in Final.
 cbn[is_zero] in Final. rewrite -BaseExpr in Final.
 have Same:Store.acc(49908%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(49952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { destruct(is_zero(Store.acc(49991%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Final. }
 rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function view false).
 change(nth false(Store.acc 49908%num(A.lane_store view))4=false).
 by rewrite Same BaseExpr.
Qed.
End DUTIMNonBRUFunctionActual.
Print Assumptions DUTIMNonBRUFunctionActual.actual_normal.
