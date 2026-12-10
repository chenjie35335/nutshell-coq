From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceJALRInstructionFields ReferenceADDSourceIndices.
Module ReferenceJALRSourceIndex.
Import ReferenceRFStandardSources.ReferenceRFStandardSources.
Theorem actual_index {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 32893%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 apply(ReferenceADDSourceIndices.ReferenceADDSourceIndices.normal_actual_field view false(ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.low_bits view Active)(ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.valid_instruction view Active)).
 have Member:32893%num \in map control(rows false)=true by vm_compute.
 have LM:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member.
 apply List.in_map_iff in LM as[r[Same RM]]. exists r. split;first exact RM. by rewrite Same.
Qed.
Print Assumptions actual_index.
End ReferenceJALRSourceIndex.
