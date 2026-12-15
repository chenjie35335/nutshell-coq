From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseGuardExclusion MemoryOrdinaryLoadInstruction
 MemoryZeroStoreInstruction DUTImmediatePayloadFormats
 ReferenceMemoryLHImmediate ReferenceMemoryLWImmediate ReferenceMemoryLHUImmediate
 ReferenceMemoryLWUImmediate ReferenceMemoryLDImmediate
 ReferenceMemoryStoreHalfImmediate ReferenceMemoryStoreWordImmediate ReferenceMemorySImmediate.
From NutProof Require IMCExceptionReferenceWord.

Module IMCExceptionReferenceFaultPattern.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Local Notation load := MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern.
Local Notation store_pattern := MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern.
Local Notation ordinary := MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.ordinary.
Local Notation ordinary_store := MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern.
Local Notation normal_i := DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i.
Local Notation normal_s := DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s.
Local Opaque Store.acc TE.vtyp.

Definition exact_pattern i word : Prop :=
 match i with
 | LH => load 1 word | LW => load 2 word
 | LHU => load 5 word | LWU => load 6 word | LD => load 3 word
 | SH => store_pattern 1 word | SW => store_pattern 2 word | SD => store_pattern 3 word
 | _ => True
 end.
Definition matching i word imm : Prop :=
 match i with
 | LH | LW | LHU | LWU | LD => ordinary word /\ imm=normal_i word
 | SH | SW | SD => ordinary_store word /\ imm=normal_s word
 | _ => True
 end.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation decoded := (Store.acc 14936%num s).
Local Notation immediate := (Store.acc 23896%num s).
Theorem pattern_at i :
 is_zero (Store.acc (key i) s)=false -> exact_pattern i decoded.
Proof.
 move=>Active.
 have P:=selected_pattern (IMCExceptionFaultRows.IMCExceptionFaultRows.selected i)
   view (selected_member i) Active.
 destruct i; try exact I; exact P.
Qed.

(* The pattern-to-immediate wrappers require an active memory port. On
   a trap the underlying selector results need only the row and 9772. *)
Theorem selected i :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key i) s)=false -> matching i decoded immediate.
Proof.
 move=>Valid Active. have P:=pattern_at i Active.
 destruct i; cbn[matching exact_pattern] in P|-*; try exact I.
 - split; first by exists 1; exact (conj Logic.eq_refl P).
   exact (ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.actual_lh_immediate view Active Valid).
 - split; first by exists 2; exact (conj Logic.eq_refl P).
   exact (ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.actual_lw_immediate view Active Valid).
 - split; first by exists 5; exact (conj Logic.eq_refl P).
   exact (ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.actual_lhu_immediate view Active Valid).
 - split; first by exists 6; exact (conj Logic.eq_refl P).
   exact (ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.actual_lwu_immediate view Active Valid).
 - split; first by exists 3; exact (conj Logic.eq_refl P).
   exact (ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.actual_ld_immediate view Active Valid).
 - split; first by exists 1; exact (conj Logic.eq_refl P).
   exact (ReferenceMemoryStoreHalfImmediate.ReferenceMemoryStoreHalfImmediate.actual_immediate view Active Valid).
 - split; first by exists 2; exact (conj Logic.eq_refl P).
   exact (ReferenceMemoryStoreWordImmediate.ReferenceMemoryStoreWordImmediate.actual_immediate view Active Valid).
 - split; first by exists 3; exact (conj Logic.eq_refl P).
   exact (ReferenceMemorySImmediate.ReferenceMemorySImmediate.actual_sd_immediate view Active Valid).
Qed.
Theorem selected_from_key i :
 is_zero (Store.acc (key i) s)=false ->
 exact_pattern i (low 32 (Store.acc 9773%num s)) /\
 matching i (low 32 (Store.acc 9773%num s)) immediate.
Proof.
 move=>A.
 have [V [_ D]]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw view i A.
 rewrite -D. exact (conj (pattern_at i A) (selected i V A)).
Qed.
End Actual.
Print Assumptions pattern_at.
Print Assumptions selected.
Print Assumptions selected_from_key.
End IMCExceptionReferenceFaultPattern.
