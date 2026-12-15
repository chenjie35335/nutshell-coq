From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryFURowSemantics DUTBitwiseDestinationControl DUTBitwiseFunctionSelection DUTMemoryFunctionSelectedInput DUTRawSourceKinds BranchInstruction DUTMemoryZeroWriteOperandDecode.
From NutProof Require DUTBranchOperandDecode DUTBranchResolvedTarget DUTBranchSelectedOperands CSRRegisterSourceKindRoute UIntForwardingFacts.
Module DUTBranchCaptureFunction.







Import NutProof.DUTBranchOperandDecode.DUTBranchOperandDecode.
Definition code:=DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code.
Definition chosen n:=NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected_row n))(code n)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0.
Lemma function_prefix_guards n:n<6 ->map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take(selected_index n)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)=map DUTClassMaskConditions.DUTClassMaskConditions.condition_node(take(selected_index n)DUTClassMaskConditions.DUTClassMaskConditions.entries0).
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Lemma function_split n:n<6 ->NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table=take(selected_index n)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table++chosen n::drop(selected_index n).+1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Lemma code_not_reserved n clear reserved:n<6 ->List.In reserved[::88;90] ->
 ((if clear then from_nat 7(code n)else from_nat 7 0)==from_nat 7 reserved)=false.
Proof.
 destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound;destruct clear;move=>[Same|[Same|Absent]];try contradiction;subst reserved;reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem normal_fields size:size<6 ->
 BranchInstruction.BranchInstruction.branch_pattern size(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50652%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(code size) /\Store.acc 50655%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=> Bound Pattern.
 have Match:andB(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 (selected_row size))=DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32 (selected_row size) by rewrite(selected_mask size Bound)(selected_literal size Bound);exact Pattern.
 have Active:=DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.pattern_selected view (selected_row size) (selected_member size Bound) Match.
 have Earlier:List.Forall(fun e=>is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(selected_index size) DUTClassMaskConditions.DUTClassMaskConditions.entries0).
 { apply List.Forall_forall. move=> e EM.
   have Full:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ EM.
   have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (prefix_disjoint size Bound) EM.
   have[_[_[_[_[Size _]]]]]:=proj1(List.Forall_forall _ _)DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.all_padded e Full.
   case Zero:(is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have Other:=DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.selected_pattern view e Full Zero.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 (selected_row size))(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 e)(size_low _ _)ltac:(rewrite(selected_mask size Bound);reflexivity)Size.
   rewrite Match Other in Cross. rewrite Cross eqxx in Different. discriminate Different. }
 have Prefix:List.Forall(fun r:NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.row=>is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(selected_index size) NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
 { apply List.Forall_forall. move=> r RM. have M:=List.in_map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard _ _ RM.
   change(List.In(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take(selected_index size) NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)))in M.
   rewrite (function_prefix_guards size Bound) in M. apply List.in_map_iff in M as[e[Same EM]].
   have Zero:=proj1(List.Forall_forall _ _)Earlier e EM. rewrite Same in Zero. exact Zero. }
 have On:is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(chosen size))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite /chosen /NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard Active.
 have[Function FU]:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.first_hit _ (chosen size)(drop(selected_index size).+1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)_ Prefix On.
 rewrite -(function_split size Bound)in Function,FU.
 have[_[FSize FValue]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have[_[USize UValue]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FSize)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_table_fold Function in FValue.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ USize)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold FU in UValue.
 exact(conj FValue UValue).
Qed.
Theorem complete_fields n :
 n<6 ->
 BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc(49908%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 7(code n) else from_nat 7 0) /\
 Store.acc(49909%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 3 0 else from_nat 3 3).
Proof.
 intros Bound Pattern. have [Function FU]:=normal_fields n Bound Pattern.
 have [CopyFunction CopyFU]:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 have [_ [FS FV]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have [_ [US UV]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite (NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FS) Function in FV. rewrite (NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ US) FU in UV.
 have [BaseType [BaseSize BaseExpr]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49952 view.
 rewrite (NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ BaseSize) in BaseExpr.
 have Base:Store.acc(49952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 7(code n) else from_nat 7 0).
 { rewrite BaseExpr /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 -FV CopyFunction. reflexivity. }
 have [_ [FUSize FUExpr]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite (NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FUSize) /DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 -UV CopyFU in FUExpr.
 have E50008:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 6 (50008%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 1) [:: true]))) Logic.eq_refl Logic.eq_refl.
 have E50007:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 7 (50007%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have E50006:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 8 (50006%num) ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50008%num)) (@Eref VarOrder.T (50007%num)))) Logic.eq_refl Logic.eq_refl.
 have E50005:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 9 (50005%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49952%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; true; true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have E50004:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 10 (50004%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (50006%num)) (@Eref VarOrder.T (50005%num)))) Logic.eq_refl Logic.eq_refl.
 have E49994:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 11 (49994%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49952%num)) (@Econst VarOrder.T (Fuint 7) [:: false; true; false; true; true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have Compare88:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.equal_right_node choices phase [::] _ _ (50005%num)(49952%num) 7(from_nat 7 88) Logic.eq_refl BaseSize BaseType E50005.
 have Compare90:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.equal_right_node choices phase [::] _ _ (49994%num)(49952%num) 7(from_nat 7 90) Logic.eq_refl BaseSize BaseType E49994.
 rewrite Base (code_not_reserved n _ 88 Bound (or_introl Logic.eq_refl)) in Compare88.
 rewrite Base (code_not_reserved n _ 90 Bound (or_intror(or_introl Logic.eq_refl))) in Compare90.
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
 rewrite (NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FinalSize) /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49990 Compare90 /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49992 Band in Final.
 cbn[is_zero] in Final. rewrite -BaseExpr in Final.
 have Same:Store.acc(49908%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(49952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { destruct(is_zero(Store.acc(49991%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Final. }
 split;last exact FUExpr. by rewrite Same Base.
Qed.
Theorem fitted_normal n:n<6 ->
 BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7(code n).
Proof.
 move=>Bound Pattern Unit.
 have[Function FU]:=complete_fields n Bound Pattern.
 have Clear:=DUTBranchSelectedOperands.DUTBranchSelectedOperands.alu_input_no_fault view Unit.
 rewrite Clear in Function.
 by rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function view false)Function.
Qed.
End Actual.
Print Assumptions fitted_normal.
End DUTBranchCaptureFunction.
