From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseFunctionSelection DUTRVCBitwiseFunctionBindings DUTLSUAtomicSelectorBindings DecoderMaskSelectedLow DecoderMaskDisjoint DecoderMaskProjection DUTMemoryFunctionSelection DUTFunctionPriorityLane0 DUTFUPriorityLane0.
From NutProof Require Import TypeFlowCertificates.
From NutProof Require DUTRVCBitwiseFunctionSelection DUTRVCBitwiseClass.
Module DUTCAndiControl.
Import DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.
Definition supported (_:unit) := true.
Definition selected_index (_:unit) := 77.
Definition selected (_:unit) := nth(Row 0%num 0%num 0 [::] 0 [::])rows 77.
Definition code (_:unit) := 7.
Lemma selected_member f : supported f=true -> List.In(selected f)rows.
Proof. destruct f;cbn[selected rows List.In nth];tauto. Qed.
Lemma preceding_disjoint f : supported f=true ->
 all(fun r=>andB(literal32(selected f))(mask32 r) != andB(literal32 r)(mask32(selected f)))(take(selected_index f)rows)=true.
Proof. destruct f;vm_compute;intros;reflexivity. Qed.
Theorem preceding_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 supported f=true ->
 pattern(selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 List.Forall(fun r=>is_zero(Store.acc(guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(selected_index f)rows).
Proof.
 intros Ordinary Pattern. have SM:=selected_member f Ordinary.
 have [SelectedMask _]:=proj1(List.Forall_forall _ _) padded_rows (selected f) SM.
 apply List.Forall_forall. intros r Member.
 have RM:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ Member.
 have [RowMask _]:=proj1(List.Forall_forall _ _) padded_rows r RM.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (preceding_disjoint f Ordinary) Member.
 case Active:(is_zero(Store.acc(guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Other:=selected_pattern view r RM Active.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32 (low 32(Store.acc(48390%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))) (mask32(selected f))(mask32 r)(size_low _ _)SelectedMask RowMask.
 rewrite Pattern Other in Cross. by rewrite Cross eqxx in Different.
Qed.
Definition chosen_row f := DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(guard(selected f))(code f)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0.
Lemma table_split f : supported f=true ->
 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table=
 take(selected_index f)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table ++ chosen_row f :: drop(selected_index f).+1 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof. destruct f;vm_compute;intro Ordinary;try discriminate Ordinary;reflexivity. Qed.
Lemma prefix_guards f : supported f=true ->
 map DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take(selected_index f)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)=map guard(take(selected_index f)rows).
Proof. destruct f;vm_compute;intro Ordinary;try discriminate Ordinary;reflexivity. Qed.
Theorem normal_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 supported f=true ->
 pattern(selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc(50652%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(code f) /\
 Store.acc(50655%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 intros Ordinary Pattern.
 have Earlier:=preceding_zero view f Ordinary Pattern.
 have Selected:=pattern_selected view (selected f)(selected_member f Ordinary)Pattern.
 have Prefix:List.Forall(fun r=>is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(selected_index f)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
 { apply List.Forall_forall. intros r Member.
   have Mapped:=List.in_map DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard _ _ Member.
   change(List.In (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(map DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take(selected_index f)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table))) in Mapped.
   rewrite (prefix_guards f Ordinary) in Mapped.
   apply List.in_map_iff in Mapped as [binding [Same BM]].
   have Zero:=proj1(List.Forall_forall _ _)Earlier binding BM. by rewrite Same in Zero. }
 have Active:is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(chosen_row f))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { change(is_zero(Store.acc(guard(selected f))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false). by rewrite Selected. }
 have [Function FU]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.first_hit _ (chosen_row f)(drop(selected_index f).+1 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table) _ Prefix Active.
 rewrite -(table_split f Ordinary) in Function,FU.
 have [_ [FS FV]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have [_ [US UV]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FS) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_table_fold Function in FV.
 rewrite (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ US) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold FU in UV.
 split;[exact FV|exact UV].
Qed.
Lemma code_not_reserved f clear reserved :
 supported f=true ->
 List.In reserved [::88;90] ->
 ((if clear then from_nat 7(code f) else from_nat 7 0)==from_nat 7 reserved)=false.
Proof.
 destruct f,clear;cbn[supported];intro Ordinary;try discriminate Ordinary;
 intros [Same|[Same|Impossible]];try contradiction;subst reserved;reflexivity.
Qed.
Theorem complete_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 supported f=true ->
 pattern(selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc(49908%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 7(code f) else from_nat 7 0) /\
 Store.acc(49909%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 3 0 else from_nat 3 3).
Proof.
 intros Ordinary Pattern. have [Function FU]:=normal_fields view f Ordinary Pattern.
 have [CopyFunction CopyFU]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 have [_ [FS FV]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have [_ [US UV]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FS) Function in FV. rewrite (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ US) FU in UV.
 have [BaseType [BaseSize BaseExpr]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49952 view.
 rewrite (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ BaseSize) in BaseExpr.
 have Base:Store.acc(49952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 7(code f) else from_nat 7 0).
 { rewrite BaseExpr /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 -FV CopyFunction. reflexivity. }
 have [_ [FUSize FUExpr]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FUSize) /DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 -UV CopyFU in FUExpr.
 have E50008:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 6 (50008%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 1) [:: true]))) Logic.eq_refl Logic.eq_refl.
 have E50007:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 7 (50007%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have E50006:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 8 (50006%num) ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50008%num)) (@Eref VarOrder.T (50007%num)))) Logic.eq_refl Logic.eq_refl.
 have E50005:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 9 (50005%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49952%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; true; true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have E50004:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 10 (50004%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (50006%num)) (@Eref VarOrder.T (50005%num)))) Logic.eq_refl Logic.eq_refl.
 have E49994:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 11 (49994%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49952%num)) (@Econst VarOrder.T (Fuint 7) [:: false; true; false; true; true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have Compare88:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.equal_right_node choices phase [::] _ _ (50005%num)(49952%num) 7(from_nat 7 88) Logic.eq_refl BaseSize BaseType E50005.
 have Compare90:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.equal_right_node choices phase [::] _ _ (49994%num)(49952%num) 7(from_nat 7 90) Logic.eq_refl BaseSize BaseType E49994.
 rewrite Base (code_not_reserved f _ 88 Ordinary (or_introl Logic.eq_refl)) in Compare88.
 rewrite Base (code_not_reserved f _ 90 Ordinary (or_intror(or_introl Logic.eq_refl))) in Compare90.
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
 split;last exact FUExpr. by rewrite Same Base.
Qed.
Definition class_tag (f:unit) := 4.
Lemma split_classes f : supported f=true ->
 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0=
 take(selected_index f)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0 ++
 (guard(selected f),class_tag f)::
 drop(selected_index f).+1 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0.
Proof. destruct f;vm_compute;intro Ordinary;try discriminate;reflexivity. Qed.
Lemma class_prefix_guards f : supported f=true ->
 map fst(take(selected_index f)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)=
 map guard(take(selected_index f)rows).
Proof. destruct f;vm_compute;intro Ordinary;try discriminate;reflexivity. Qed.
Theorem decoded_class {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 supported f=true ->
 pattern(selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(class_tag f).
Proof.
 intros Ordinary Pattern.
 have Earlier:=preceding_zero view f Ordinary Pattern.
 have Selected:=pattern_selected view _ (selected_member f Ordinary)Pattern.
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(selected_index f)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0).
 { apply List.Forall_forall. intros row Member.
   have Mapped:=List.in_map fst _ _ Member.
   change(List.In row.1(map fst(take(selected_index f)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0))) in Mapped.
   rewrite(class_prefix_guards f Ordinary)in Mapped.
   apply List.in_map_iff in Mapped as [binding [Same BM]].
   have Zero:=proj1(List.Forall_forall _ _)Earlier binding BM. by rewrite Same in Zero. }
 rewrite(DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_0 view)(split_classes f Ordinary).
 have Active:is_zero(Store.acc(guard(selected f))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Selected.
 rewrite(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (guard(selected f),class_tag f) _ _ Prefix Active). reflexivity.
Qed.
Theorem actual_class {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 supported f=true ->
 pattern(selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then class_tag f else 0).
Proof.
 intros Ordinary Pattern. have Head:=decoded_class view f Ordinary Pattern.
 have Actual:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
 cbn[DUTClassBitPatternTags.DUTClassBitPatternTags.class_id]in Actual.
 rewrite Actual. unfold DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class.
 case Fault:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 rewrite -(DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false). exact Head.
Qed.
Print Assumptions complete_fields.
Print Assumptions actual_class.
End DUTCAndiControl.
