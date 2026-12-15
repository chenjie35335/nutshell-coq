From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceMemoryInstructionView ReferenceImmediateMuxSemantics
 RVCInstructionPatterns DecoderMaskProjection.
From NutProof Require IMCExceptionReferenceOriginHints IMCExceptionReferenceOriginIllegal.

Module IMCExceptionReferenceOriginRaw.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionReferenceOriginBreak.IMCExceptionReferenceOriginBreak.
Import IMCExceptionReferenceOriginHints.IMCExceptionReferenceOriginHints.
Import IMCExceptionReferenceOriginIllegal.IMCExceptionReferenceOriginIllegal.
Local Opaque TE.vtyp Store.acc.

Lemma class28 word :
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 28 (low 32 (low 16 word))=true ->
 low 16 word=c_ebreak.
Proof.
 unfold RVCInstructionPatterns.RVCInstructionPatterns.class_guard, RVCInstructionPatterns.RVCInstructionPatterns.matches.
 move/andP=>[/eqP Match _].
 have Low:=DecoderMaskProjection.DecoderMaskProjection.fitted_masked_match_low
   16 64 (low 32 (low 16 word))
   (RVCInstructionPatterns.RVCInstructionPatterns.mask (RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 28))
   (RVCInstructionPatterns.RVCInstructionPatterns.literal (RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 28))
   Logic.eq_refl Logic.eq_refl (Logic.eq_sym Match).
 have B:16<=32 by reflexivity. rewrite (low_low _ B) (low_low _ (leqnn 16)) in Low.
 exact Low.
Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Local Notation eqn := (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view).

Theorem machine_unblocked :
 Store.acc 9626%num s=[::true;true] -> is_zero (Store.acc 41233%num s)=false.
Proof.
 move=>M. have NoFetch:=no_fetch_page_fault view M.
 have A:=proj1 (eqn (179,32) 41235%num _ Logic.eq_refl Logic.eq_refl).
 change (TE.vtyp 41235%num te=Fuint 1) in A.
 have [B V]:=node_legacy _ _ _ _ _ _ _ (eqn (179,33) 41234%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in V. cbn[LoFirrtl.type_of_fexpr] in B,V.
 rewrite A in B. rewrite A NoFetch in V.
 change (Store.acc 41234%num s=[::true]) in V.
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (eqn (179,34) 41233%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_ref in W. cbn[LoFirrtl.type_of_fexpr] in W. by rewrite W B V.
Qed.
Theorem machine_low :
 Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 9772%num s)=false ->
 low 16 (Store.acc 14936%num s)=low 16 (Store.acc 9773%num s).
Proof.
 move=>M V. have B:16<=32 by reflexivity.
 by rewrite (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view)
   V (machine_unblocked M) (low_low _ B).
Qed.

Theorem raw_break :
 Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 9772%num s)=false ->
 low 16 (Store.acc 9773%num s)=c_ebreak ->
 Store.acc 14810%num s=[::true] /\ Store.acc 14917%num s=from_nat 6 2.
Proof.
 move=>M V Break. apply (compressed_break_cause view M V).
 by rewrite (machine_low M V).
Qed.
Theorem raw_break_row :
 Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 9772%num s)=false ->
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 28 (low 32 (low 16 (Store.acc 9773%num s)))=true ->
 Store.acc 14810%num s=[::true] /\ Store.acc 14917%num s=from_nat 6 2.
Proof.
 move=>M V Class. exact (raw_break M V (class28 _ Class)).
Qed.
Theorem raw_hint f :
 Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 9772%num s)=false ->
 hint f (low 16 (Store.acc 9773%num s)) ->
 Store.acc 14810%num s=[::true] /\ Store.acc 14917%num s=from_nat 6 2.
Proof.
 move=>M V H. rewrite -(machine_low M V) in H.
 have [D E]:=hint_event view f V H.
 exact (conj E (illegal_cause view M V D)).
Qed.
End Actual.
Print Assumptions machine_unblocked.
Print Assumptions machine_low.
Print Assumptions raw_break.
Print Assumptions raw_break_row.
Print Assumptions raw_hint.
End IMCExceptionReferenceOriginRaw.
