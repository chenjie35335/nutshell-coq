From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryStoreFormatData DUTMemoryReportWidthMap DUTMemoryReportWidthOwnerStep DUTLSURequestSize.
Module MemoryWidthRequestFormatData.
Theorem width_format_data {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)a b:
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width true(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width a b) ->
 Store.acc 95%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format a b(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7572%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Idle Width.
 have[c[d[Word Size]]]:=DUTLSURequestSize.DUTLSURequestSize.actual_size_two_bits choices phase previous inputs states view.
 have[Write Read]:=DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.actual_width_maps view c d Size.
 unfold DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width in Width. rewrite Write in Width.
 destruct a,b,c,d;try discriminate Width;
 exact(DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.idle_format_data view _ _ Idle Word).
Qed.
Print Assumptions width_format_data.
End MemoryWidthRequestFormatData.
