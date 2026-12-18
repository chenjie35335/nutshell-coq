From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerSnapshot CheckerWiring RFPortReference RFPortEffect
 FixedCSRSelect FixedCSRGPR FixedCSRGPRFull.
Module FixedCSRGPRHold.
Import RFPortReference.ReferenceLayout RFPortEffect.RFEffect.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation opcode := FixedCSRSelect.FixedCSRSelect.active.
Local Notation invalid := FixedCSRGPR.FixedCSRGPR.illegal.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp lanes writes.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem held f e : opcode s f=true -> invalid s f -> List.In e lanes ->
 C.fit (Fuint 64) (Store.acc (CheckerWiring.right_source (path e)) s) =
 low 64 (Store.acc (state_reg e) s).
Proof.
 move=> Hit Bad Member. rewrite (effect snap e Member) /reference_source.
 case: (is_zero (Store.acc 11610%num s));first reflexivity.
 have Value:=FixedCSRGPRFull.FixedCSRGPRFull.unchanged snap (config e) f
  (Store.acc (state_reg e) s) Hit Bad.
 exact (Logic.eq_trans (Logic.eq_sym (selected (config e) s (state_reg e) writes)) Value).
Qed.
End Runtime.
Print Assumptions held.
End FixedCSRGPRHold.
