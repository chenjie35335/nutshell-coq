From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CompressedMemoryDecodeSelection CompressedMemoryImmediateFields
 CompressedMemoryLsuInputFields ReferenceCompressedMemoryReadFields ReferenceCompressedMemoryImmediate
 ReferenceCompressedMemoryVirtualAddress ReferenceRFIndexedReadBindings.
From NutProof Require IMCExceptionReferenceCompressedRaw.
Module IMCExceptionSystemCompressedBase.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.
Import ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.
Import ReferenceCompressedMemoryReadFields.ReferenceCompressedMemoryReadFields.
Import CompressedMemoryImmediateFields.CompressedMemoryImmediateFields.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque TE.vtyp Store.acc.

Definition count op := match op with CLW|CLWSP|CSW|CSWSP=>2 | _=>3 end.
Definition bank op (r:Store.t) :=
 ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier
  (to_nat (CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op (Store.acc 9773%num r))).
Definition reference_misalignment (r:Store.t) :=
 exists op,
   IMCExceptionReferenceCompressedRaw.IMCExceptionReferenceCompressedRaw.legal_memory op (Store.acc 9773%num r) /\
   is_zero (Store.acc (guard op) r)=false /\
   low (count op) (Store.acc (virtual_leaf op) r)<>zeros (count op) /\
   low (count op) (Store.acc (base_read op) r)<>zeros (count op) /\
   low (count op) (Store.acc (bank op r) r)<>zeros (count op).

Lemma base_indices op word :
 let index:=to_nat (CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op word) in
 index= 2 \/ (8<=index /\ index<16).
Proof.
 have Prime:8<=to_nat (cat (extract 9 7 word) (from_nat 2 1)) /\
                to_nat (cat (extract 9 7 word) (from_nat 2 1))<16.
 { rewrite to_nat_cat size_extract.
   change (8<=to_nat (extract 9 7 word)+8 /\ to_nat (extract 9 7 word)+8<8+8).
   have Bound:=to_nat_bounded (extract 9 7 word). rewrite size_extract in Bound.
   split;first exact (leq_addl _ _). rewrite ltn_add2r. exact Bound. }
 destruct op;first [right;exact Prime | left;reflexivity].
Qed.

Theorem bank_witness r :
 reference_misalignment r ->
 exists op index, (index= 2 \/ (8<=index /\ index<16)) /\
   index=to_nat (CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op (Store.acc 9773%num r)) /\
   is_zero (Store.acc (guard op) r)=false /\
   low (count op) (Store.acc (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier index) r)
    <>zeros (count op).
Proof.
 move=> [op [_ [Active [_ [_ Fail]]]]].
 exists op, (to_nat (CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op (Store.acc 9773%num r))).
 split;first exact (base_indices op _).
 split;first reflexivity. exact (conj Active Fail).
Qed.

(* The offset of each compressed memory operation is a multiple of
   its transfer width, including both stack-pointer load/store pairs. *)
Lemma scaled op word :
 low (count op) (immediate op word)=zeros (count op).
Proof.
 have Prefix:exists tail,immediate op word=zeros (count op) ++ tail.
 { destruct op; eexists; reflexivity. }
 move:Prefix=>[tail E]. rewrite /low immediate_size E take_size_cat;last exact (size_zeros _).
 by destruct op; rewrite cats0.
Qed.

Lemma sum_residue op left right :
 low (count op) right=zeros (count op) ->
 low (count op) (LoFirrtl.addB_ext left right)=low (count op) left.
Proof.
 move=> Zero.
 have Positive:(2 ^ Z.of_nat (count op) <> 0)%Z by destruct op;discriminate.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -!to_Zpos_mod_pow2 LoFirrtl.to_Zpos_addB_ext.
 by rewrite -(Z.add_mod_idemp_r (to_Zpos left) (to_Zpos right) _ Positive)
    (@to_Zpos_mod_pow2 right (count op)) Zero to_Zpos_zeros Z.add_0_r.
Qed.

Section Actual.
Context {choices phase previous inputs states} (obs:edge_view choices phase previous inputs states).
Local Notation r := (lane_store obs).

Theorem same_residue op :
 is_zero (Store.acc (guard op) r)=false ->
 low (count op) (Store.acc (virtual_leaf op) r)=low (count op) (Store.acc (base_read op) r) /\
 low (count op) (Store.acc (base_read op) r)=low (count op) (Store.acc (bank op r) r).
Proof.
 move=> Active.
 have Bound:count op<=64 by destruct op.
 split.
 - rewrite (actual_virtual_sum obs op)
     (ReferenceCompressedMemoryImmediate.ReferenceCompressedMemoryImmediate.actual_immediate obs op Active)
     !fit_uint_low (low_low _ Bound).
   have Zero:low (count op) (low 64 (immediate op (Store.acc 9773%num r)))=zeros (count op).
   { by rewrite (low_low _ Bound) scaled. }
   by rewrite (sum_residue op _ _ Zero) (low_low _ Bound).
 - by rewrite (actual_base_read obs op Active) fit_uint_low (low_low _ Bound).
Qed.

Theorem misaligned op :
 IMCExceptionReferenceCompressedRaw.IMCExceptionReferenceCompressedRaw.legal_memory op (Store.acc 9773%num r) ->
 is_zero (Store.acc (guard op) r)=false ->
 low (count op) (Store.acc (virtual_leaf op) r)<>zeros (count op) ->
 reference_misalignment r.
Proof.
 move=> Legal Active Fail.
 have [Address Base]:=same_residue op Active.
 exists op. split;first exact Legal. split;first exact Active. split;first exact Fail.
 rewrite Address in Fail. split;first exact Fail. by rewrite -Base.
Qed.
End Actual.
Print Assumptions base_indices.
Print Assumptions bank_witness.
Print Assumptions scaled.
Print Assumptions sum_residue.
Print Assumptions same_residue.
Print Assumptions misaligned.
End IMCExceptionSystemCompressedBase.
