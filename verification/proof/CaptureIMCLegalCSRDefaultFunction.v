From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTIMCLegalCSRMaskExclusion FrontendIMCLegalInstructionDomain DUTBitwiseFunctionSelection DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic CSRRegisterSourceKindRoute ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module CaptureIMCLegalCSRDefaultFunction.
Theorem actual_capture_fu3_zero {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 3 ->
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7 0.
Proof.
 move=>IM InputFU.
 have[CopyFunction CopyFU]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 have[BaseType[BaseSize BaseExpr]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49952 view.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ BaseSize)in BaseExpr.
 have BaseLink:=BaseExpr.
 rewrite /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 CopyFunction in BaseExpr.
 have[FUType[FUSize FUExpr]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FUSize)/DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 CopyFU in FUExpr.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ FUSize)in InputFU.
 have BaseZero:Store.acc 49952%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0.
 { case Fault:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in BaseExpr,FUExpr.
   - have NormalFU:DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 by rewrite -FUExpr InputFU.
     have Zero:=DUTIMCLegalCSRMaskExclusion.DUTIMCLegalCSRMaskExclusion.actual_normal_fu3_function_zero view IM NormalFU.
     by rewrite Zero in BaseExpr.
   - exact BaseExpr. }
 have GuardEq:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 12 49991%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 49909%num)(@Econst VarOrder.T(Fuint 1)[::false]))Logic.eq_refl Logic.eq_refl.
 have[_ Guard]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ GuardEq Logic.eq_refl.
 rewrite value_binary in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite FUType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal InputFU in Guard.
 change(Store.acc 49991%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Guard.
 have[_[FinalSize Final]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 view.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FinalSize)/DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 Guard in Final.
 change(Store.acc 49908%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952(ActualRegisterLane.ActualRegisterLane.lane_store view))in Final.
 rewrite -BaseLink BaseZero in Final.
 rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function view false). exact Final.
Qed.

End CaptureIMCLegalCSRDefaultFunction.
