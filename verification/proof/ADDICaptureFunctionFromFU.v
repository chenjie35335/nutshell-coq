From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ADDICaptureWritebackFields CSRRegisterSourceKindRoute UIntForwardingFacts.
From NutProof Require Import LoExpressionFacts.
Module ADDICaptureFunctionFromFU.
Import ADDICaptureWritebackFields.ADDICaptureWritebackFields.
Import DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.





Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem base_fields:
 NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 /\
 Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=>Pattern. have Match:=ADDICaptureWritebackFields.ADDICaptureWritebackFields.pattern_selected view Pattern.
 have Selected:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern_selected view NutProof.ADDICaptureWritebackFields.ADDICaptureWritebackFields.selected NutProof.ADDICaptureWritebackFields.ADDICaptureWritebackFields.selected_member Match.
 have Earlier:List.Forall(fun r=>is_zero(Store.acc(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 0 NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.rows).
 { apply List.Forall_forall. move=>r Member.
   have RM:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ Member.
   have[SM _]:=proj1(List.Forall_forall _ _)NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.padded_rows NutProof.ADDICaptureWritebackFields.ADDICaptureWritebackFields.selected NutProof.ADDICaptureWritebackFields.ADDICaptureWritebackFields.selected_member.
   have[TM _]:=proj1(List.Forall_forall _ _)NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.padded_rows r RM.
   have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ADDICaptureWritebackFields.ADDICaptureWritebackFields.prefix_disjoint Member.
   case Active:(is_zero(Store.acc(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have Other:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.selected_pattern view r RM Active.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.mask32 NutProof.ADDICaptureWritebackFields.ADDICaptureWritebackFields.selected)(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.mask32 r)(size_low _ _)SM TM.
   rewrite Match Other in Cross. by rewrite Cross eqxx in Different. }
 have Prefix:List.Forall(fun r=>is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 0 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
 { apply List.Forall_forall. move=>r Member. have InMap:=List.in_map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard _ _ Member.
   change(List.In(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take 0 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)))in InMap. rewrite NutProof.ADDICaptureWritebackFields.ADDICaptureWritebackFields.prefix_guards in InMap.
   apply List.in_map_iff in InMap as[b[Same BM]]. have Zero:=proj1(List.Forall_forall _ _)Earlier b BM. by rewrite Same in Zero. }
 have Active:is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard NutProof.ADDICaptureWritebackFields.ADDICaptureWritebackFields.selected)64 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite /= Selected.
 have[Function FU]:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.first_hit _ (NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard NutProof.ADDICaptureWritebackFields.ADDICaptureWritebackFields.selected)64 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0)(drop 1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table) _ Prefix Active.
 rewrite -NutProof.ADDICaptureWritebackFields.ADDICaptureWritebackFields.table_split in Function,FU.
 have[_[FSize FValue]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have[_[USize UValue]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FSize)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_table_fold Function in FValue.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ USize)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold FU in UValue.
 exact(conj FValue UValue).
Qed.
Lemma reserved_codes clear reserved:List.In reserved[::88;90] ->
 ((if clear then from_nat 7 64 else from_nat 7 0)==from_nat 7 reserved)=false.
Proof. destruct clear;move=>[Same|[Same|Absent]];try contradiction;subst reserved;reflexivity. Qed.
Theorem complete_fields:
 NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 49908%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 7 64 else from_nat 7 0) /\
 Store.acc 49909%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 3 0 else from_nat 3 3).
Proof.
 move=>Pattern. have [Function FU]:=base_fields Pattern.
 have [CopyFunction CopyFU]:=fault_copies view.
 have [_ [FS FV]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have [_ [US UV]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite (low_from_size _ _ FS) Function in FV. rewrite (low_from_size _ _ US) FU in UV.
 have [BaseType [BaseSize BaseExpr]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49952 view.
 rewrite (low_from_size _ _ BaseSize) in BaseExpr.
 have Base:Store.acc(49952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 7 64 else from_nat 7 0).
 { rewrite BaseExpr /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 -FV CopyFunction. reflexivity. }
 have [_ [FUSize FUExpr]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite (low_from_size _ _ FUSize) /DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 -UV CopyFU in FUExpr.
 have E50008:=extra_equation view 6 (50008%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 1) [:: true]))) Logic.eq_refl Logic.eq_refl.
 have E50007:=extra_equation view 7 (50007%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have E50006:=extra_equation view 8 (50006%num) ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50008%num)) (@Eref VarOrder.T (50007%num)))) Logic.eq_refl Logic.eq_refl.
 have E50005:=extra_equation view 9 (50005%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49952%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; true; true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have E50004:=extra_equation view 10 (50004%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (50006%num)) (@Eref VarOrder.T (50005%num)))) Logic.eq_refl Logic.eq_refl.
 have E49994:=extra_equation view 11 (49994%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49952%num)) (@Econst VarOrder.T (Fuint 7) [:: false; true; false; true; true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have Compare88:=equal_right_node choices phase [::] _ _ (50005%num)(49952%num) 7(from_nat 7 88) Logic.eq_refl BaseSize BaseType E50005.
 have Compare90:=equal_right_node choices phase [::] _ _ (49994%num)(49952%num) 7(from_nat 7 90) Logic.eq_refl BaseSize BaseType E49994.
 rewrite Base (reserved_codes _ 88 (or_introl Logic.eq_refl)) in Compare88.
 rewrite Base (reserved_codes _ 90 (or_intror(or_introl Logic.eq_refl))) in Compare90.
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
 rewrite (low_from_size _ _ FinalSize) /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49990 Compare90 /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49992 Band in Final.
 cbn[is_zero] in Final. rewrite -BaseExpr in Final.
 have Same:Store.acc(49908%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(49952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { destruct(is_zero(Store.acc(49991%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Final. }
 split;last exact FUExpr. by rewrite Same Base.
Qed.
Theorem fitted_input_fu_zero_function:
 NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7 64.
Proof.
 move=>Pattern InputFU.
 have[Function FU]:=complete_fields Pattern.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in InputFU.
 have[_[Size _]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Size)FU in InputFU.
 have Clear:is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case E:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in InputFU;first exact E. discriminate InputFU. }
 split;first exact Clear.
 rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function view false).
 by rewrite Function Clear.
Qed.
End Actual.
Print Assumptions base_fields.
Print Assumptions complete_fields.
Print Assumptions fitted_input_fu_zero_function.
End ADDICaptureFunctionFromFU.
