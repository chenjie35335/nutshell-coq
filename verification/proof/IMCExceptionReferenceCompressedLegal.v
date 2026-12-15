From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CompressedMemoryDecodeSelection IMCCompressedWordView DecoderMaskProjection.
From NutProof Require IMCExceptionReferenceCompressedRaw.

Module IMCExceptionReferenceCompressedLegal.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.
Import CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.
Import IMCExceptionReferenceCompressedRaw.IMCExceptionReferenceCompressedRaw.
Local Notation row_guard := RVCInstructionPatterns.RVCInstructionPatterns.class_guard.
Local Opaque TE.vtyp Store.acc.

(* A successful class guard rules out every earlier mask. Two guarded
   matches on one halfword must therefore identify the same row. *)
Lemma ordered i j word : i<33 -> row_guard i word=true -> row_guard j word=true -> i<=j.
Proof.
 move=>Bound First /andP [Match _].
 case Le:(i<=j); first reflexivity.
 have Lt:j<i by rewrite ltnNge Le.
 have No:=RVCInstructionPatterns.RVCInstructionPatterns.earlier_false _ _ _ Bound Lt First.
 by rewrite Match in No.
Qed.
Lemma unique_row i j word : i<33 -> j<33 -> row_guard i word=true -> row_guard j word=true -> i=j.
Proof.
 move=>Bi Bj A B. apply/eqP. rewrite eqn_leq. apply/andP.
 exact (conj (ordered _ _ _ Bi A B) (ordered _ _ _ Bj B A)).
Qed.
Lemma pattern_short op word : pattern op word -> low 2 word!=ones 2.
Proof.
 move=>P. have Mask:low 2 (mask op)=ones 2 by destruct op; reflexivity.
 have Low:=DecoderMaskProjection.DecoderMaskProjection.fitted_masked_match_low
  2 64 word (mask op) (literal op) Logic.eq_refl Mask (Logic.eq_sym (elimT eqP P)).
 rewrite Low. destruct op; reflexivity.
Qed.
Lemma pattern_low op word : pattern op word -> pattern op (low 32 word).
Proof.
 move=>P. have L:=f_equal (low 32) (Logic.eq_sym (elimT eqP P)).
 rewrite (low_low _ (Logic.eq_refl true:32<=64))
   DecoderMaskProjection.DecoderMaskProjection.low_andB in L.
 apply (from_low_match op (low 32 word)). rewrite (low_low _ (leqnn 32)).
 destruct op; exact L.
Qed.
Lemma memory_class op word : pattern op word -> row_guard (row op) (low 32 (low 16 word))=true.
Proof.
 move=>P. have In:List.In (row op) c_rows.
 { apply (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _).
   destruct op; reflexivity. }
 rewrite -(class_guard_low16 _ _ In).
 exact (class_guard op (low 32 word) (pattern_low _ _ P)).
Qed.
Theorem legal_memory_of_pattern op word :
 imc_word word -> pattern op word -> legal_memory op word.
Proof.
 move=>Legal P.
 have [r [Member [Class Fields]]]:=IMCCompressedWordView.IMCCompressedWordView.actual_compressed
   word Legal (pattern_short _ _ P).
 have Bound:=proj1 (List.Forall_forall _ _) rows_bound r Member.
 have Match:=memory_class op word P.
 have Same:=unique_row _ _ _ Bound (row_bound op) Class Match.
 subst r. exact (conj Match Fields).
Qed.

(* For the two stack loads the broad opcode mask does not test rd.
   The same-row legality witness supplies its nonzero-register condition. *)
Corollary stack_load_rd op word :
 (op=CLWSP \/ op=CLDSP) -> imc_word word -> pattern op word ->
 extract 11 7 word!=zeros 5.
Proof.
 move=>Stack Legal P. have [_ Fields]:=legal_memory_of_pattern op word Legal P.
 have RD:extract 11 7 (low 32 (low 16 word))!=zeros 5.
 { destruct Stack as [E|E]; subst op; exact Fields. }
 by rewrite (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl)
   (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 16 _ Logic.eq_refl) in RD.
Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation raw := (Store.acc 9773%num s).
Theorem raw_active op :
 Store.acc 9626%num s=[::true;true] -> is_zero (Store.acc 9772%num s)=false ->
 imc_word raw -> pattern op raw -> is_zero (Store.acc (guard op) s)=false.
Proof.
 move=>M V Legal P. exact (memory_active view op M V (legal_memory_of_pattern _ _ Legal P)).
Qed.
Theorem raw_clear op :
 Store.acc 9626%num s=[::true;true] -> Store.acc 14638%num s=zeros 64 ->
 is_zero (Store.acc 9772%num s)=false -> imc_word raw -> pattern op raw ->
 is_zero (Store.acc 14810%num s)=true.
Proof.
 move=>M R V Legal P. exact (memory_clear view op M R V (legal_memory_of_pattern _ _ Legal P)).
Qed.
End Actual.
Print Assumptions legal_memory_of_pattern.
Print Assumptions stack_load_rd.
Print Assumptions raw_active.
Print Assumptions raw_clear.
End IMCExceptionReferenceCompressedLegal.
