From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCLWDestinationFields ReferenceCLDDestinationFields ReferenceCompressedSPLoadDestination CheckerCompressedLoadReferenceEffect CompressedMemoryDestinationLookup.
Module ReferenceCompressedLoadDestination.
Theorem actual_destination{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(CheckerCompressedLoadReferenceEffect.CheckerCompressedLoadReferenceEffect.destination op)(ActualRegisterLane.ActualRegisterLane.lane_store view)=CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct op;move=>Load Active;try discriminate Load.
 - exact(ReferenceCLWDestinationFields.ReferenceCLWDestinationFields.actual_destination view Active).
 - exact(ReferenceCLDDestinationFields.ReferenceCLDDestinationFields.actual_destination view Active).
 - exact(ReferenceCompressedSPLoadDestination.ReferenceCompressedSPLoadDestination.actual_destination view ReferenceCompressedSPLoadDestination.ReferenceCompressedSPLoadDestination.O.CLWSP Active).
 - exact(ReferenceCompressedSPLoadDestination.ReferenceCompressedSPLoadDestination.actual_destination view ReferenceCompressedSPLoadDestination.ReferenceCompressedSPLoadDestination.O.CLDSP Active).
Qed.
End ReferenceCompressedLoadDestination.
