From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTMemoryReportWidthOwnerStep DUTLSUFunctionSize DUTMemoryReportWidthMap ParameterizedRFTransitionCone.
Module DUTMemoryCapturedFunctionWidth.





Theorem idle_capture_function_width {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) write :
 Store.acc (44938%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 exists a b,
 firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(extract 1 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (7966%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=[::a;b] /\
 NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width write (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 (DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width a b).
Proof.
 move=> Idle.
 have [a [b [_ Size]]]:=DUTLSURequestSize.DUTLSURequestSize.actual_size_two_bits choices phase previous inputs states view.
 have [Write Read]:=DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.actual_width_maps view a b Size.
 have EXSize:=DUTLSUFunctionSize.DUTLSUFunctionSize.idle_request_size view Idle.
 set packed:=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(extract 1 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (7966%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
 change (Store.acc (101%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zext 1 packed) in EXSize.
 have PackedSize:size packed = 2.
 { rewrite /packed NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Padding:=@low_zext 1 packed. rewrite PackedSize in Padding.
 have Match:=f_equal (low 2) EXSize. rewrite Size Padding in Match.
 change ([::a;b]=packed) in Match.
 exists a,b. split; first by symmetry.
 destruct write; unfold NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width; rewrite ?Write ?Read; destruct a,b; reflexivity.
Qed.
Print Assumptions idle_capture_function_width.
End DUTMemoryCapturedFunctionWidth.
