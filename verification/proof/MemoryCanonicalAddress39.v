From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryReportAddressRoute ParameterizedRFTransitionCone.
Module MemoryCanonicalAddress39.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* Address representation alone; no queue, owner, translation outcome or
   cross-processor equality appears in this predicate. *)
Definition canonical word:Prop:=size word= 64 /\
 high 25 word=(if is_zero(extract 38 38 word)then zeros 25 else ones 25).
Lemma sign_low39 word:extract 38 38(low 39 word)=extract 38 38 word.
Proof. unfold extract. by rewrite low_low. Qed.
Theorem format_roundtrip word:canonical word ->
 DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.address_format(LoCircuit.LoCircuit.fit(Fuint 39)word)=word.
Proof.
 move=>[Width Upper].
 unfold DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.address_format.
 rewrite !P.fit_uint_low sign_low39 -Upper.
 have Split:low 39 word++high 25 word=word by apply cat_low_high;exact(Logic.eq_sym Width).
 rewrite Split. by rewrite -Width low_size.
Qed.
Print Assumptions format_roundtrip.
End MemoryCanonicalAddress39.
