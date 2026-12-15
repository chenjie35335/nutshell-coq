From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CompressedMemoryDecodeSelection ReferenceMemoryForwardValidCore.
Module ReferenceCompressedLoadReadValid.
Theorem actual_read_valid{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Load Active.
 have[Valid _]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view op Active.
 have Member:List.In(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op,None)(ReferenceMemoryForwardValidCore.ReferenceMemoryForwardValidCore.rows false).
 { destruct op;try discriminate Load;vm_compute;tauto. }
 exact(ReferenceMemoryForwardValidCore.ReferenceMemoryForwardValidCore.actual_valid_from_class view false _ None Member Valid Active I).
Qed.
End ReferenceCompressedLoadReadValid.
