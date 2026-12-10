From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTIMCSRMaskExclusion FrontendIMInstructionDomain DUTBitwiseFunctionSelection DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic CSRRegisterSourceKindRoute ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module CaptureIMCSRDefaultFunction.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module F:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.
Module U:=DUTFUPriorityLane0.DUTFUPriorityLane0.
Module S:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Theorem actual_capture_fu3_zero {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.im_word(Store.acc 3388%num(A.lane_store view)) ->
 C.fit(Fuint 3)(Store.acc 3347%num(A.lane_store view))=from_nat 3 3 ->
 C.fit(Fuint 7)(Store.acc 3346%num(A.lane_store view))=from_nat 7 0.
Proof.
 move=>IM InputFU.
 have[CopyFunction CopyFU]:=S.fault_copies view.
 have[BaseType[BaseSize BaseExpr]]:=F.field_49952 view.
 rewrite(S.low_from_size _ _ BaseSize)in BaseExpr.
 have BaseLink:=BaseExpr.
 rewrite /F.value_49952 CopyFunction in BaseExpr.
 have[FUType[FUSize FUExpr]]:=U.field_49909 view.
 rewrite(S.low_from_size _ _ FUSize)/U.value_49909 CopyFU in FUExpr.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!P.fit_idempotent(P.fit_at_width 3 _ FUSize)in InputFU.
 have BaseZero:Store.acc 49952%num(A.lane_store view)=from_nat 7 0.
 { case Fault:(is_zero(Store.acc 50659%num(A.lane_store view)))in BaseExpr,FUExpr.
   - have NormalFU:U.value_50655(A.lane_store view)=from_nat 3 3 by rewrite -FUExpr InputFU.
     have Zero:=DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.actual_normal_fu3_function_zero view IM NormalFU.
     by rewrite Zero in BaseExpr.
   - exact BaseExpr. }
 have GuardEq:=S.extra_equation view 12 49991%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 49909%num)(@Econst VarOrder.T(Fuint 1)[::false]))Logic.eq_refl Logic.eq_refl.
 have[_ Guard]:=P.node_legacy choices phase[::]_ _ _ _ GuardEq Logic.eq_refl.
 rewrite value_binary in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite FUType P.value_ref P.value_literal InputFU in Guard.
 change(Store.acc 49991%num(A.lane_store view)=[::false])in Guard.
 have[_[FinalSize Final]]:=F.field_49908 view.
 rewrite(S.low_from_size _ _ FinalSize)/F.value_49908 Guard in Final.
 change(Store.acc 49908%num(A.lane_store view)=F.value_49952(A.lane_store view))in Final.
 rewrite -BaseLink BaseZero in Final.
 rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function view false). exact Final.
Qed.
Print Assumptions actual_capture_fu3_zero.
End CaptureIMCSRDefaultFunction.
