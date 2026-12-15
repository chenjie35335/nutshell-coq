From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require JALRActualResolvedTarget DUTBitwiseFunctionSelection DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic CSRRegisterSourceKindRoute UIntForwardingFacts.
From NutProof Require Import LoExpressionFacts.
Module JALRCaptureFunctionModes.

Import DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.


Definition base_function(direct:bool):nat:=if direct then 88 else 90.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem normal_modes:
 (Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(90) /\
 Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 exists f,LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7(NutProof.JALRActualResolvedTarget.JALRActualResolvedTarget.code f).
Proof.
 move=>[Function FU]InputFU.
 have [CopyFunction CopyFU]:=fault_copies view.
 have [_ [FS FV]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have [_ [US UV]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite (low_from_size _ _ FS) Function in FV. rewrite (low_from_size _ _ US) FU in UV.
 have [BaseType [BaseSize BaseExpr]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49952 view.
 rewrite (low_from_size _ _ BaseSize) in BaseExpr.
 have Base:Store.acc(49952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 7(90) else from_nat 7 0).
 { rewrite BaseExpr /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 -FV CopyFunction. reflexivity. }
 have [_ [FUSize FUExpr]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite (low_from_size _ _ FUSize) /DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 -UV CopyFU in FUExpr.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in InputFU.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ FUSize)FUExpr in InputFU.
 have Clear:is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case E:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in InputFU;first exact E. discriminate InputFU. }
 split;first exact Clear.
 rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function view false).
 have[_[FinalSize Final]]:=NutProof.DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 view.
 rewrite(low_from_size _ _ FinalSize)in Final.
 rewrite Final /NutProof.DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 /NutProof.DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49990 /NutProof.DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49993 /NutProof.DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49995 /NutProof.DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49992 -BaseExpr Base Clear.
 destruct(is_zero(Store.acc 49991%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(Store.acc 49994%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(Store.acc 49996%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(Store.acc 50000%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(Store.acc 50004%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 first[exists NutProof.JALRActualResolvedTarget.JALRActualResolvedTarget.Normal;reflexivity|exists NutProof.JALRActualResolvedTarget.JALRActualResolvedTarget.Call;reflexivity|exists NutProof.JALRActualResolvedTarget.JALRActualResolvedTarget.Return;reflexivity].
Qed.
End Actual.
Print Assumptions normal_modes.
End JALRCaptureFunctionModes.
