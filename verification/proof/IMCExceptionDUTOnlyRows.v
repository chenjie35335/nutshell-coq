From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryInstructionRows DUTRawRegisterIndex FrontendIMCLegalNonAtomicOpcode
 CompressedMemoryDecodeSelection ReferenceMemoryWidthFromMask DUTIMCLegalNormalFU3SystemInstruction.
From NutProof Require IMCExceptionReferenceFaultKey IMCExceptionSystemMemoryRow IMCExceptionSystemPacketHistory.
Module IMCExceptionDUTOnlyRows.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.
Import IMCExceptionSystemPacketHistory.IMCExceptionSystemPacketHistory.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.
Import IMCExceptionReferenceOriginBreak.IMCExceptionReferenceOriginBreak.
Import CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.
Import ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.
Import DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.
Local Notation mem := IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.memory.
Local Opaque Store.acc TE.vtyp.

Definition byte_fn fn := fn=from_nat 7 0 \/ fn=from_nat 7 4 \/ fn=from_nat 7 8.
Definition ordinary_word word := exists i,mem i /\ source_pattern i word.
Definition compressed_word word fn := exists op,pattern op word /\ fn=from_nat 7(function op).
Definition row_cases word fn := byte_fn fn \/ ordinary_word word \/ compressed_word word fn.
Definition covers d :=
 forall word fn, fn=from_nat 7(function_tag d) ->
 andB (low 32 word) (dut_mask d)=dut_literal d -> row_cases word fn.

(* Partition the actual 19 LSU decoder rows without a request-valid
   premise. The three byte rows cannot give an address misalignment. *)
Lemma rows : List.Forall covers selectors.
Proof.
 unfold selectors. repeat apply List.Forall_cons;last exact (List.Forall_nil _).
 all: unfold covers;intros word fn Fn Match.
 - left. by left.
 - right. left. exists LH. split;first exact I. exact Match.
 - right. left. exists LW. split;first exact I. exact Match.
 - left. right. by left.
 - right. left. exists LHU. split;first exact I. exact Match.
 - left. right. by right.
 - right. left. exists SH. split;first exact I. exact Match.
 - right. left. exists SW. split;first exact I. exact Match.
 - right. left. exists LWU. split;first exact I. exact Match.
 - right. left. exists LD. split;first exact I. exact Match.
 - right. left. exists SD. split;first exact I. exact Match.
 - right. right. exists CLW. split;last exact Fn. apply from_low_match. exact Match.
 - right. right. exists CLD. split;last exact Fn. apply from_low_match. exact Match.
 - right. right. exists CSW. split;last exact Fn. apply from_low_match. exact Match.
 - right. right. exists CSD. split;last exact Fn. apply from_low_match. exact Match.
 - right. right. exists CLWSP. split;last exact Fn. apply from_low_match. exact Match.
 - right. right. exists CLDSP. split;last exact Fn. apply from_low_match. exact Match.
 - right. right. exists CSWSP. split;last exact Fn. apply from_low_match. exact Match.
 - right. right. exists CSDSP. split;last exact Fn. apply from_low_match. exact Match.
Qed.

Lemma break_word word :
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 28 word=true -> low 16 word=c_ebreak.
Proof.
 unfold RVCInstructionPatterns.RVCInstructionPatterns.class_guard,RVCInstructionPatterns.RVCInstructionPatterns.matches.
 move/andP=>[/eqP Match _].
 exact(DecoderMaskProjection.DecoderMaskProjection.fitted_masked_match_low
    16 64 word
    (RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 28))
    (RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 28))
    Logic.eq_refl Logic.eq_refl (Logic.eq_sym Match)).
Qed.

Section Source.
Context {choices p old input st p0 prev i s p1 earlier sample result}
 (capture:edge_view choices p old input st)
 (ex:edge_view choices p0 prev i s)
 (obs:edge_view choices p1 earlier sample result).
Local Notation src := (lane_store capture).
Local Notation d := (lane_store ex).
Local Notation r := (lane_store obs).
Local Notation raw := (Store.acc 9773%num r).
Hypothesis Packet:packet src d.
Hypothesis Code:raw=low 32(Store.acc 7678%num d).
Hypothesis Legal:imc_word raw.

Lemma same_input : raw=low 32(Store.acc 3388%num src).
Proof. by rewrite Code (proj1 Packet) fit_uint_low (low_low _ (erefl true:32<=64)). Qed.

Theorem lsu_rows : Store.acc 7967%num d=from_nat 3 1 -> row_cases raw (Store.acc 7966%num d).
Proof.
 move=>LSU. have [_ [[FU [Fn _]] _]]:=Packet.
 rewrite (IMCExceptionSystemOwner.IMCExceptionSystemOwner.port_function ex) in Fn.
 rewrite LSU in FU.
 have W:raw=low 32(Store.acc 48390%num src).
 { by rewrite same_input (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 capture)
     fit_uint_low (low_low _ (erefl true:32<=64)). }
 have Different:=FrontendIMCLegalNonAtomicOpcode.FrontendIMCLegalNonAtomicOpcode.imc_non_atomic raw Legal.
 rewrite W (low_low _ (erefl true:7<=32)) in Different.
 have [row [Member [_ [Value Mask]]]]:=DUTMemoryInstructionRows.DUTMemoryInstructionRows.input_selected_instruction
   capture Different (Logic.eq_sym FU).
 apply((proj1(List.Forall_forall _ _) rows) row Member raw _ (Logic.eq_trans Fn Value)).
 rewrite W (low_low _ (leqnn 32)). exact Mask.
Qed.

Theorem csr_raises :
 IMCExceptionSystemCapture.IMCExceptionSystemCapture.frontend_clear capture ->
 Store.acc 7967%num d=from_nat 3 3 ->
 Store.acc 9626%num r=[::true;true] -> is_zero(Store.acc 9772%num r)=false ->
 is_zero(Store.acc 14810%num r)=true -> False.
Proof.
 move=>Clear CSR M Valid Quiet.
 have [NotCall NotBreak]:=no_quiet_system obs M Valid Quiet.
 have Decoded:imc_word(Store.acc 3388%num src).
 { apply(proj1(imc_word_low32 _)). by rewrite -same_input. }
 have [Gate _]:=IMCExceptionSystemCapture.IMCExceptionSystemCapture.gates capture Clear.
 have Front:=proj1(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff capture)
    ltac:(by rewrite Gate).
 have [_ [[FU _] _]]:=Packet. rewrite CSR in FU.
 have [Call|[Break|Compressed]]:=DUTIMCLegalNormalFU3SystemInstruction.DUTIMCLegalNormalFU3SystemInstruction.actual_source_system
    capture Decoded Front (Logic.eq_sym FU).
 - apply NotCall. by rewrite same_input (low_low _ (leqnn 32)).
 - apply NotBreak. by rewrite same_input (low_low _ (leqnn 32)).
 - have Raw:low 16 raw=c_ebreak by rewrite same_input (low_low _ (erefl true:16<=32)) (break_word _ Compressed).
   have [On _]:=IMCExceptionReferenceOriginRaw.IMCExceptionReferenceOriginRaw.raw_break obs M Valid Raw.
   by rewrite On in Quiet.
Qed.
End Source.
End IMCExceptionDUTOnlyRows.
