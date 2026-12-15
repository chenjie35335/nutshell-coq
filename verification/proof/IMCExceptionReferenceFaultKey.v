From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceMemoryInstructionView
 DecoderMaskSelectedLow MemoryOrdinaryLoadInstruction MemoryZeroStoreInstruction.
From NutProof Require IMCExceptionReferenceOriginRaw IMCExceptionReferenceFaultAddress.

Module IMCExceptionReferenceFaultKey.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Import ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Local Notation load := MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern.
Local Notation store_pattern := MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern.
Local Opaque TE.vtyp Store.acc.

Definition source_pattern i word : Prop :=
 match i with
 | ECALL => low 32 word=from_N 32 115
 | EBREAK => low 32 word=from_N 32 1048691
 | LH => load 1 word | LW => load 2 word
 | LHU => load 5 word | LWU => load 6 word | LD => load 3 word
 | SH => store_pattern 1 word | SW => store_pattern 2 word | SD => store_pattern 3 word
 end.
Definition aligned i s : Prop :=
 match i with
 | ECALL | EBREAK => False
 | LH | LHU | SH => is_zero (extract 0 0 (effective s))=true
 | LW | LWU | SW => is_zero (extract 1 0 (effective s))=true
 | LD | SD => is_zero (extract 2 0 (effective s))=true
 end.
Definition aligned_bits i s : Prop :=
 match i with
 | ECALL | EBREAK => False
 | LH | LHU | SH => extract 0 0 (effective s)=zeros 1
 | LW | LWU | SW => extract 1 0 (effective s)=zeros 2
 | LD | SD => extract 2 0 (effective s)=zeros 3
 end.
Lemma aligned_zero i s : aligned i s -> aligned_bits i s.
Proof.
 destruct i; cbn[aligned aligned_bits]; move=>On; try exact On;
 have Z:=is_zero_zeros On; rewrite size_extract in Z; exact Z.
Qed.
Lemma mask_of_source i word : source_pattern i word ->
 andB (low 32 word) (mask32 (selected i))=literal32 (selected i).
Proof.
 destruct i; cbn[source_pattern]; move=>H; try exact H.
 - rewrite H. reflexivity.
 - rewrite H. reflexivity.
Qed.
Lemma source_low i word : source_pattern i (low 32 word) <-> source_pattern i word.
Proof.
 destruct i; cbn[source_pattern];
 try unfold MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern;
 try unfold MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern;
 rewrite (low_low _ (leqnn 32)); exact (iff_refl _).
Qed.
Lemma not_false (b:bool) : (b=false -> False) -> b=true.
Proof. destruct b; first by []. move=>N. exact (False_rect _ (N Logic.eq_refl)). Qed.
Lemma quiet_alignment i s :
 Store.acc 9626%num s=[::true;true] -> ~sum_condition i s -> aligned i s.
Proof.
 move=>M N. destruct i; cbn[aligned sum_condition] in N|-*;
 first [exact (N M) | exact (N I) | exact (not_false _ N)].
Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation raw := (Store.acc 9773%num s).

(* No reference memory-valid or virtual-memory condition is used. *)
Theorem key_value i :
 Store.acc 9626%num s=[::true;true] -> is_zero (Store.acc 9772%num s)=false ->
 source_pattern i raw -> Store.acc (key i) s=[::true].
Proof.
 move=>Machine Valid Pattern.
 have Member:=selected_member i.
 have [MB [MS [LB LS]]]:=proj1 (List.Forall_forall _ _) ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.facts (selected i) Member.
 have Match:andB (low 32 (Store.acc 14936%num s)) (mask32 (selected i))=literal32 (selected i).
 { rewrite (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view)
     Valid (IMCExceptionReferenceOriginRaw.IMCExceptionReferenceOriginRaw.machine_unblocked view Machine)
     (low_low _ (leqnn 32)).
   exact (mask_of_source _ _ Pattern). }
 exact (DecoderMaskSelectedLow.DecoderMaskSelectedLow.guard_from_mask_low
   choices phase [::] (view_types view) s (mask_id (selected i)) (key i) 14936%num
   32 (mask_width (selected i)) (mask_bits (selected i)) (literal_width (selected i))
   (literal_bits (selected i)) MB MS LB LS
   (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)
   (node_equation view (selected i) _ _ Member (or_introl Logic.eq_refl))
   (node_equation view (selected i) _ _ Member (or_intror (or_introl Logic.eq_refl))) Match).
Qed.
Theorem active i :
 Store.acc 9626%num s=[::true;true] -> is_zero (Store.acc 9772%num s)=false ->
 source_pattern i raw -> is_zero (Store.acc (key i) s)=false.
Proof. move=>M V P. by rewrite (key_value i M V P). Qed.

Theorem clear_sum i :
 Store.acc 9626%num s=[::true;true] -> is_zero (Store.acc 9772%num s)=false ->
 source_pattern i raw -> is_zero (Store.acc 14810%num s)=true ->
 ~sum_condition i s.
Proof.
 move=>M V P Clear Fault.
 have Raised:=owner_raises view i V (active i M V P)
   (proj2 (event_condition_sum view i) Fault).
 by rewrite Raised in Clear.
Qed.
Theorem clear_aligned i :
 Store.acc 9626%num s=[::true;true] -> is_zero (Store.acc 9772%num s)=false ->
 source_pattern i raw -> is_zero (Store.acc 14810%num s)=true ->
 aligned i s.
Proof. move=>M V P C. exact (quiet_alignment i s M (clear_sum i M V P C)). Qed.

Theorem clear_bits i :
 Store.acc 9626%num s=[::true;true] -> is_zero (Store.acc 9772%num s)=false ->
 source_pattern i raw -> is_zero (Store.acc 14810%num s)=true ->
 aligned_bits i s.
Proof. move=>M V P C. exact (aligned_zero i s (clear_aligned i M V P C)). Qed.
Theorem no_quiet_system :
 Store.acc 9626%num s=[::true;true] -> is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc 14810%num s)=true ->
 low 32 raw <> from_N 32 115 /\ low 32 raw <> from_N 32 1048691.
Proof.
 move=>M V C. split.
 - move=>P. exact (clear_aligned ECALL M V P C).
 - move=>P. exact (clear_aligned EBREAK M V P C).
Qed.
End Actual.
Print Assumptions key_value.
Print Assumptions active.
Print Assumptions clear_sum.
Print Assumptions clear_aligned.
Print Assumptions clear_bits.
Print Assumptions no_quiet_system.
End IMCExceptionReferenceFaultKey.
