From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTMemoryReportWidthOwnerStep DUTLSUFunctionSize DUTMemoryReportWidthMap ParameterizedRFTransitionCone.
Module DUTMemoryCapturedFunctionWidth.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module O:=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Theorem idle_capture_function_width {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) write :
 Store.acc (44938%num)(L.lane_store view)=[::false;false;false] ->
 exists a b,
 C.fit(Fuint 2)(extract 1 0(C.fit(Fuint 7)(Store.acc (7966%num)(L.lane_store view))))=[::a;b] /\
 O.captured_width write (L.lane_store view)=from_nat 7 (DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width a b).
Proof.
 move=> Idle.
 have [a [b [_ Size]]]:=DUTLSURequestSize.DUTLSURequestSize.actual_size_two_bits choices phase previous inputs states view.
 have [Write Read]:=DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.actual_width_maps view a b Size.
 have EXSize:=DUTLSUFunctionSize.DUTLSUFunctionSize.idle_request_size view Idle.
 set packed:=C.fit(Fuint 2)(extract 1 0(C.fit(Fuint 7)(Store.acc (7966%num)(L.lane_store view)))).
 change (Store.acc (101%num)(L.lane_store view)=zext 1 packed) in EXSize.
 have PackedSize:size packed = 2.
 { rewrite /packed P.fit_uint_low size_low. reflexivity. }
 have Padding:=@low_zext 1 packed. rewrite PackedSize in Padding.
 have Match:=f_equal (low 2) EXSize. rewrite Size Padding in Match.
 change ([::a;b]=packed) in Match.
 exists a,b. split; first by symmetry.
 destruct write; unfold O.captured_width; rewrite ?Write ?Read; destruct a,b; reflexivity.
Qed.
Print Assumptions idle_capture_function_width.
End DUTMemoryCapturedFunctionWidth.
