From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ParameterizedRFTransitionCone.
Module MscratchInstructionFields.
(* This is the concrete checker instruction expression, kept pure so field
   clients do not import the whole token-history closure merely for bit algebra. *)
Definition checker_expression word := LoCircuit.LoCircuit.fit (Fuint 32)
 (LoCircuit.LoCircuit.fit (Fuint 32) (LoCircuit.LoCircuit.fit (Fuint 32)
 (extract 31 0 (LoCircuit.LoCircuit.fit (Fuint 64) word)))).
Lemma extract31_0 word : extract 31 0 word=low 32 word.
Proof.
 unfold extract. change (high 32 (low 32 word)=low 32 word).
 rewrite -{1}(size_low 32 word). exact (high_size _).
Qed.
Lemma checker_expression_low word : checker_expression word=low 32 (LoCircuit.LoCircuit.fit (Fuint 64) word).
Proof.
 unfold checker_expression. rewrite extract31_0.
 by rewrite !(@ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 32 _ (size_low 32 _)).
Qed.
Theorem same_token_field word hi lo : hi<32 ->
 extract hi lo (checker_expression word)=extract hi lo (LoCircuit.LoCircuit.fit (Fuint 64) word).
Proof.
 move=> Bound. have Bound':hi+1<=32 by rewrite addn1.
 rewrite checker_expression_low /extract (low_low _ Bound'). reflexivity.
Qed.
Corollary csr_fields word :
 extract 31 20 (checker_expression word)=extract 31 20 (LoCircuit.LoCircuit.fit (Fuint 64) word) /\
 extract 19 15 (checker_expression word)=extract 19 15 (LoCircuit.LoCircuit.fit (Fuint 64) word) /\
 extract 14 12 (checker_expression word)=extract 14 12 (LoCircuit.LoCircuit.fit (Fuint 64) word).
Proof. repeat split; apply same_token_field; reflexivity. Qed.
Print Assumptions same_token_field.
End MscratchInstructionFields.
