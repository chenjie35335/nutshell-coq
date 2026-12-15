From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTBitwiseFunctionSelection CSRRegisterSourceKindRoute DUTIMNonBRUFunctionTables DUTIMNormalFU3Tables DUTIMNormalFU3Matches DUTIMCSRMaskExclusion FrontendIMInstructionDomain DUTRawRegisterIndex DecoderMaskDisjoint DecoderMaskProjection ParameterizedRFTransitionCone.
Module DUTIMNonBRUFunctionActual.














Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp Store.acc.
Local Opaque DUTClassMaskConditions.DUTClassMaskConditions.entries0 DUTClassMaskConditions.DUTClassMaskConditions.entries1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Lemma non_system_original r:List.In r DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.rows ->List.In r ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows.
Proof. exact(@DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.filtered_member ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_row (fun r=>~~IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r))ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows r). Qed.
Lemma fu3_entry_original e:List.In e DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.entries ->List.In e(DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Proof. exact(@DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.filtered_member DUTClassMaskConditions.DUTClassMaskConditions.entry(fun e=>DUTClassMaskConditions.DUTClassMaskConditions.condition_node e\in DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.guards)(DUTClassMaskConditions.DUTClassMaskConditions.entries false)e). Qed.
Lemma disjoint_match r e word:
 List.In r DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.rows ->List.In e DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.entries ->
 ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r=andB(low 32 word)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r) ->DUTClassMaskConditions.DUTClassMaskConditions.matches e word=false.
Proof.
 move=>Member Entry Pattern.
 have Row:=proj1(List.Forall_forall _ _)ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.members r(non_system_original r Member).
 have[Width _]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded r Row.
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.disjoint Member.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table Entry.
 case Selected:(DUTClassMaskConditions.DUTClassMaskConditions.matches e word);last reflexivity.
 move/eqP:Selected=>Selected.
 change(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e=LoCircuit.LoCircuit.fit(Fuint 64)(andB word(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)))in Selected.
 have Other:=f_equal(low 32)Selected.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:32<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB in Other.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)(low 32(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e))(size_low _ _)Width(size_low _ _).
 rewrite -Pattern -Other in Cross. by rewrite Cross eqxx in Different.
Qed.
Lemma matches_fit64 e word:DUTClassMaskConditions.DUTClassMaskConditions.matches e(LoCircuit.LoCircuit.fit(Fuint 64)word)=DUTClassMaskConditions.DUTClassMaskConditions.matches e word.
Proof.
 unfold DUTClassMaskConditions.DUTClassMaskConditions.matches. rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 by rewrite(low_low _ (Logic.eq_refl true:64<=64)).
Qed.
Theorem actual_normal{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 nth false(DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952(ActualRegisterLane.ActualRegisterLane.lane_store view))4=false.
Proof.
 move=>[r[IM Pattern0]]NonBRU. have Pattern:=esym Pattern0.
 have Mask:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.opcode_masks IM.
 move/eqP:Mask=>Mask.
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 7(low 32(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)Mask Pattern0.
 rewrite(low_low _(erefl true:7<=32))in Low.
 have NonRow:IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)=false.
 { unfold IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode in NonBRU|-*. by rewrite -Low. }
 have Member:List.In r DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.rows.
 { apply List.filter_In. split;first exact IM. by rewrite NonRow. }
 apply DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.value_49952_clear. move=>guard InGuard.
 have Cover:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.coverage InGuard.
 have[e[Entry Same]]:=@DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.has_list_exists DUTClassMaskConditions.DUTClassMaskConditions.entry(fun e=>DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==guard)DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.entries Cover.
 move/eqP:Same=>Same.
 have Raw:=DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view.
 have RawPattern:ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r=andB(low 32(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)by rewrite -Raw.
 have Zero:=disjoint_match r e _ Member Entry RawPattern.
 have Actual:=DUTClassMaskConditions.DUTClassMaskConditions.actual_condition view false e(fu3_entry_original e Entry).
 change(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in Actual.
 rewrite -matches_fit64 Zero Same in Actual. by rewrite Actual.
Qed.
Theorem actual_input{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 nth false(LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))4=false.
Proof.
 move=>IM NonBRU. have BaseBit:=actual_normal view IM NonBRU.
 have[BaseType[BaseSize BaseExpr]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49952 view.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ BaseSize)in BaseExpr.
 have Not88:(Store.acc 49952%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 7 88)=false.
 { apply/eqP=>Same. rewrite -BaseExpr Same in BaseBit. discriminate BaseBit. }
 have Not90:(Store.acc 49952%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 7 90)=false.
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
 change(nth false(Store.acc 49908%num(ActualRegisterLane.ActualRegisterLane.lane_store view))4=false).
 by rewrite Same BaseExpr.
Qed.
End DUTIMNonBRUFunctionActual.
Print Assumptions DUTIMNonBRUFunctionActual.actual_normal.
