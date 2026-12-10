From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceJALRInstructionFields ReferenceRFStandardDestination.
Module ReferenceJALRDestination.
Import ReferenceRFStandardSources.ReferenceRFStandardSources.
Import ReferenceBitwiseDestination.ReferenceBitwiseDestination.
Lemma selected_member:32893%num \in map control rows=true.
Proof. vm_compute. reflexivity. Qed.
Theorem actual_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 32893%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have [Valid [_ Instruction]]:=ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.active_instruction view Active.
 apply(ReferenceRFStandardDestination.ReferenceRFStandardDestination.actual_field view (ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.low_bits view Active)Valid Instruction).
 have M:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ selected_member.
 apply List.in_map_iff in M as[r[Same RM]]. exists r. split;first exact RM. by rewrite Same.
Qed.
Print Assumptions actual_field.
End ReferenceJALRDestination.
