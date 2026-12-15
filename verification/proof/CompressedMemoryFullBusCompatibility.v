From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Seqs.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryStoreFormatData MemoryStoreFormatProjection MemoryStoreFullBusFormatCompatibility ParameterizedRFTransitionCone.
Module CompressedMemoryFullBusCompatibility.
(* LoCircuit.LoCircuit.SW's reference bus carries the full source register. LoCircuit.LoCircuit.SWSP's
   reference bus carries a zero-extended low word. These are bus
   representation conditions; neither states an architectural violation. *)
Theorem csw_iff source:
 DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format false true source=LoCircuit.LoCircuit.fit(Fuint 64)source <->
 extract 63 32 source=extract 31 0 source.
Proof.
 rewrite MemoryStoreFormatProjection.MemoryStoreFormatProjection.format_selected /MemoryStoreFormatProjection.MemoryStoreFormatProjection.selected.
 have Width:size(DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat2(extract 31 0 source))=64.
 { exact(MemoryStoreFullBusFormatCompatibility.MemoryStoreFullBusFormatCompatibility.repeat2_width (extract 31 0 source)32(size_extract _ _ _)). }
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width) /DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat2 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Split:low 32(LoCircuit.LoCircuit.fit(Fuint 64)source)++high 32(LoCircuit.LoCircuit.fit(Fuint 64)source)=LoCircuit.LoCircuit.fit(Fuint 64)source.
 { apply cat_low_high. by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:32<=64))in Split.
 rewrite -(MemoryStoreFormatProjection.MemoryStoreFormatProjection.extract_low 31 source)in Split.
 change(extract 31 0 source++extract 63 32 source=low 64 source)in Split.
 rewrite -Split.
 split.
 - move=>Equal. symmetry. exact(@catsl_inj bool (extract 31 0 source)(extract 31 0 source)(extract 63 32 source)Equal).
 - move=>Same. by rewrite Same.
Qed.
Theorem cswsp_iff source:
 DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format false true source=LoCircuit.LoCircuit.fit(Fuint 64)(zext 32(extract 31 0 source)) <->
 extract 31 0 source=zeros 32.
Proof.
 have Result:=MemoryStoreFullBusFormatCompatibility.MemoryStoreFullBusFormatCompatibility.word_iff source.
 unfold MemoryStoreFullBusFormatCompatibility.MemoryStoreFullBusFormatCompatibility.reference_format in Result.
 rewrite(MemoryStoreFullBusFormatCompatibility.MemoryStoreFullBusFormatCompatibility.extract_fit 31 source Logic.eq_refl)in Result.
 exact Result.
Qed.
End CompressedMemoryFullBusCompatibility.
Print Assumptions CompressedMemoryFullBusCompatibility.csw_iff.
Print Assumptions CompressedMemoryFullBusCompatibility.cswsp_iff.
