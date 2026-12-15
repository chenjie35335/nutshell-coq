From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutProof Require RFPhaseCorrespondence RFOperandIndexedReadBridge RFPhaseIndexedReadBridge ReferenceRFSharedTypeCertificates.
Module MemoryAddressRFIndexed.
Theorem from_full state index:
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation state ->
 RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation index state.
Proof.
 move=>Full Positive Bound.
 have[PM RM]:=RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.pair_members index Positive Bound.
 have Member:List.In index(iota 1 31).
 { apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in. rewrite mem_iota. apply/andP. split;[exact Positive|exact Bound]. }
 have[PI[RI _]]:=proj1(List.Forall_forall _ _)RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.paired_fields index Member.
 apply(Full _ _ PM RM). by rewrite PI RI.
Qed.
End MemoryAddressRFIndexed.
