From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceCLWLoadDataShape ReferenceCLDLoadDataShape ReferenceCLWSPLoadDataShape ReferenceCLDSPLoadDataShape CompressedMemoryDecodeSelection ReferenceCompressedMemoryVirtualAddress ReferenceLDDataShape.
Module ReferenceCompressedLoadDataShape.
Definition leaf op:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW=>27268%num|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD=>24307%num|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP=>27890%num|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP=>24881%num|_=>0%num end.
Definition calculate op value:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP=>sext 32(low 32 value)|_=>value end.
Theorem actual_leaf{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->
 Store.acc(leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate op(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc(ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.virtual_leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 destruct op;move=>Load;try discriminate Load.
 - exact(ReferenceCLWLoadDataShape.ReferenceCLWLoadDataShape.actual_leaf view).
 - exact(ReferenceCLDLoadDataShape.ReferenceCLDLoadDataShape.actual_leaf view).
 - exact(ReferenceCLWSPLoadDataShape.ReferenceCLWSPLoadDataShape.actual_leaf view).
 - exact(ReferenceCLDSPLoadDataShape.ReferenceCLDSPLoadDataShape.actual_leaf view).
Qed.
End ReferenceCompressedLoadDataShape.
