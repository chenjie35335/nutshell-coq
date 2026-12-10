From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryStoreDoubleData DUTMemoryReportWidthMap DUTMemoryReportWidthOwnerStep DUTLSURequestSize.
Module MemoryDoubleWidthRequestData.
Theorem double_width_data {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width true(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 ->
 Store.acc 95%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7572%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Idle Width.
 have[a[b[Word Size]]]:=DUTLSURequestSize.DUTLSURequestSize.actual_size_two_bits choices phase previous inputs states view.
 have[Write Read]:=DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.actual_width_maps view a b Size.
 unfold DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width in Width. rewrite Write in Width.
 destruct a,b;try discriminate Width.
 exact(DUTMemoryStoreDoubleData.DUTMemoryStoreDoubleData.idle_double_data view Idle Word).
Qed.
Print Assumptions double_width_data.
End MemoryDoubleWidthRequestData.
