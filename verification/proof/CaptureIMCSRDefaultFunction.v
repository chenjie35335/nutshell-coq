From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTIMCSRMaskExclusion FrontendIMInstructionDomain DUTBitwiseFunctionSelection DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic CSRRegisterSourceKindRoute ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module CaptureIMCSRDefaultFunction.








Theorem actual_capture_fu3_zero {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 3 ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7 0.
Proof.
 move=>IM InputFU.
 have[CopyFunction CopyFU]:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 have[BaseType[BaseSize BaseExpr]]:=NutProof.DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49952 view.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ BaseSize)in BaseExpr.
 have BaseLink:=BaseExpr.
 rewrite /NutProof.DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 CopyFunction in BaseExpr.
 have[FUType[FUSize FUExpr]]:=NutProof.DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FUSize)/NutProof.DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 CopyFU in FUExpr.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ FUSize)in InputFU.
 have BaseZero:Store.acc 49952%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0.
 { case Fault:(is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in BaseExpr,FUExpr.
   - have NormalFU:NutProof.DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 by rewrite -FUExpr InputFU.
     have Zero:=DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.actual_normal_fu3_function_zero view IM NormalFU.
     by rewrite Zero in BaseExpr.
   - exact BaseExpr. }
 have GuardEq:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 12 49991%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 49909%num)(@Econst VarOrder.T(Fuint 1)[::false]))Logic.eq_refl Logic.eq_refl.
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ GuardEq Logic.eq_refl.
 rewrite value_binary in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite FUType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal InputFU in Guard.
 change(Store.acc 49991%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Guard.
 have[_[FinalSize Final]]:=NutProof.DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 view.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FinalSize)/NutProof.DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 Guard in Final.
 change(Store.acc 49908%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Final.
 rewrite -BaseLink BaseZero in Final.
 rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function view false). exact Final.
Qed.
Print Assumptions actual_capture_fu3_zero.
End CaptureIMCSRDefaultFunction.
