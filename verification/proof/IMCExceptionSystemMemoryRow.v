From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryFunctionSelectedInput DUTDecoderLSUNonAtomic DUTQueueFunctionDecoderRoute.
From NutProof Require IMCExceptionSystemClass IMCExceptionReferenceWord IMCExceptionFaultOwnerCommit.
Module IMCExceptionSystemMemoryRow.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionSystemClass.IMCExceptionSystemClass.
Import ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Local Opaque Store.acc TE.vtyp.
Local Notation refrow := IMCExceptionFaultRows.IMCExceptionFaultRows.selected.

Definition memory i : Prop := match i with EBREAK|ECALL=>False | _=>True end.
Definition writes i := match i with SH|SW|SD=>true | _=>false end.
Definition width_code i := match i with
 | LH|LHU|SH=>1 | LW|LWU|SW=>2 | LD|SD=>3 | _=>0 end.
Definition decoder_row i := match i with
 | LH=>30 | LW=>31 | LHU=>33 | LWU=>46 | LD=>47
 | SH=>35 | SW=>36 | SD=>48 | _=>0 end.
Definition function_code i := match i with
 | LH=>1 | LW=>2 | LHU=>5 | LWU=>6 | LD=>3
 | SH=>9 | SW=>10 | SD=>11 | _=>0 end.
Definition pattern i word := andB (low 32 word) (mask32 (refrow i))=literal32 (refrow i).

Lemma tables i : memory i ->
 let n:=decoder_row i in
 n<124 /\ all (different n) (iota 0 n)=true /\
 low 64 (mask n)=mask n /\
 mask n=zext 32 (mask32 (refrow i)) /\ size (mask32 (refrow i))=32 /\
 lit n=zext 32 (literal32 (refrow i)) /\
 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind (row n))=from_nat 3 1 /\ DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_tag (row n)=function_code i.
Proof. destruct i;cbn[memory];intro Mem;try contradiction;vm_compute;repeat split. Qed.

Theorem decode_match i word :
 memory i -> pattern i word ->
 IMCExceptionSystemClass.IMCExceptionSystemClass.selected (decoder_row i) word.
Proof.
 move=> Mem Pattern.
 have [Bound [Earlier [Keep [Mask [Size [Lit _]]]]]]:=tables i Mem.
 have Hit:matches (decoder_row i) word.
 { unfold matches. unfold pattern in Pattern. apply/eqP. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB Keep Mask Lit.
   by rewrite (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow
     32 32 word _ Size) Pattern. }
 split;first exact Bound. split;first exact Hit.
 move=> m Less. refine (prior _ _ _ Bound Less _ Hit).
 exact (allP Earlier m ltac:(by rewrite mem_iota)).
Qed.
Section Capture.
Context {choices phase previous inputs states}
 (capture:edge_view choices phase previous inputs states).
Local Notation s := (lane_store capture).

(* The default substitution on a fault changes the FU to CSR. *)
Theorem unit_at i : memory i -> pattern i (Store.acc 3388%num s) ->
 LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc 3347%num s)=
 if is_zero (Store.acc 50659%num s) then from_nat 3 1 else from_nat 3 3.
Proof.
 move=> Mem Match.
 have [_ FU]:=actual_decode capture _ (decode_match i _ Mem Match).
 have [_ [_ [_ [_ [_ [_ [Code _]]]]]]]:=tables i Mem.
 have [_ [_ A]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 capture.
 have [_ Copy]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies capture.
 rewrite (DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function capture false)
   (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source capture false)
   !fit_idempotent fit_uint_low A /DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 Copy FU Code.
 by case:(is_zero _).
Qed.

Theorem function_at i : memory i -> pattern i (Store.acc 3388%num s) ->
 LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc 3347%num s)=from_nat 3 1 ->
 LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc 3346%num s)=from_nat 7 (function_code i).
Proof.
 move=> Mem Match Unit.
 have [Fn _]:=actual_decode capture _ (decode_match i _ Mem Match).
 have [_ [_ [_ [_ [_ [_ [_ Code]]]]]]]:=tables i Mem.
 have [_ [_ A]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 capture.
 rewrite (DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function capture false)
   (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source capture false)
   !fit_idempotent fit_uint_low A in Unit.
 have [NoModify _]:=DUTMemoryFunctionSelectedInput.DUTMemoryFunctionSelectedInput.full_lsu_tables capture Unit.
 have [_ [_ V]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 capture.
 by rewrite (DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function capture false)
   (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.function_port_source capture false)
   !fit_idempotent fit_uint_low V NoModify Fn Code.
Qed.
End Capture.

Theorem committed_pattern {choices p0 p1 p2 prev i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 prev i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2) i :
 Store.acc 9772%num (lane_store obs)=[::true] ->
 is_zero (Store.acc (key i) (lane_store obs))=false ->
 pattern i (Store.acc 7678%num (lane_store ex)).
Proof.
 move=> Commit Key.
 have [_ [_ Raw]]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw obs i Key.
 have Match:=selected_pattern (refrow i) obs (selected_member i) Key.
 have [_ [_ [Word [Event Input]]]]:=
   IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.committed_instruction ex wb obs Commit.
 rewrite Raw Input Event Word !(low_low _ (leqnn 32))
   (low_low _ (Logic.eq_refl true:32<=64)) in Match.
 exact Match.
Qed.
Lemma source_pattern i w source :
 pattern i w -> w=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 3388%num source) ->
 pattern i (Store.acc 3388%num source).
Proof.
 move=> Match Word. unfold pattern in Match.
 by rewrite Word fit_uint_low (low_low _ (Logic.eq_refl true:32<=64)) in Match.
Qed.
Print Assumptions decode_match.
Print Assumptions unit_at.
Print Assumptions function_at.
Print Assumptions committed_pattern.
End IMCExceptionSystemMemoryRow.
