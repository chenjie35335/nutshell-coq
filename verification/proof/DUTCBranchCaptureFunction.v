From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryFURowSemantics DUTBitwiseDestinationControl DUTBitwiseFunctionSelection DUTMemoryFunctionSelectedInput DUTRawSourceKinds BranchInstruction DUTMemoryZeroWriteOperandDecode.
From NutProof Require CControlCaptureDecode DUTBranchCaptureFunction DUTBranchOperandDecode DUTBranchResolvedTarget DUTBranchSelectedOperands CSRRegisterSourceKindRoute UIntForwardingFacts.
Module DUTCBranchCaptureFunction.






Definition index op:=match op with NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ=>1|_=>0 end.
Definition branch_op op:=op=NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CBEQZ \/ op=NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ.
Definition code:=DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code.
Definition code_not_reserved:=DUTBranchCaptureFunction.DUTBranchCaptureFunction.code_not_reserved.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem complete_fields op :
 branch_op op ->NutProof.CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc(49908%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 7(code(index op)) else from_nat 7 0) /\
 Store.acc(49909%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 3 0 else from_nat 3 3).
Proof.
 intros Cases Pattern. have Bound:index op<6 by destruct Cases as[Case|Case];subst op;reflexivity.
 have [Function[FU _]]:=NutProof.CControlCaptureDecode.CControlCaptureDecode.base_fields view op Pattern.
 have FunctionCode:Store.acc 50652%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(code(index op)).
 { destruct Cases as[Case|Case];subst op;exact Function. } clear Function. rename FunctionCode into Function.
 have [CopyFunction CopyFU]:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 have [_ [FS FV]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have [_ [US UV]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite (NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FS) Function in FV. rewrite (NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ US) FU in UV.
 have [BaseType [BaseSize BaseExpr]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49952 view.
 rewrite (NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ BaseSize) in BaseExpr.
 have Base:Store.acc(49952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 7(code(index op)) else from_nat 7 0).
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
 rewrite Base (code_not_reserved(index op) _ 88 Bound (or_introl Logic.eq_refl)) in Compare88.
 rewrite Base (code_not_reserved(index op) _ 90 Bound (or_intror(or_introl Logic.eq_refl))) in Compare90.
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
Theorem fitted_normal op:branch_op op ->NutProof.CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7(code(index op)).
Proof.
 move=>Cases Pattern Unit. have[Function FU]:=complete_fields op Cases Pattern.
 have Clear:=DUTBranchSelectedOperands.DUTBranchSelectedOperands.alu_input_no_fault view Unit.
 rewrite Clear in Function.
 by rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function view false)Function.
Qed.
End Actual.
Print Assumptions fitted_normal.
End DUTCBranchCaptureFunction.
