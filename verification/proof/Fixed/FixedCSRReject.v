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
From NutFixed Require Import CheckerSnapshot FixedCSRGPRLayout FixedCSRGPR
 FixedCSRWriter FixedCSRWriterBindings FixedCSRAccess FixedCSRDecision FixedCSRStateFrame
 FixedCSRRequested FixedCSRPresence FixedCSRPermit FixedCSRImplemented FixedCSRSelect.
Module FixedCSRReject.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics
 FixedCSRWriterBindings.FixedCSRWriterBindings FixedCSRWriter.FixedCSRWriter.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation code := FixedCSRAccess.FixedCSRAccess.value_code.
Local Notation keys := FixedCSRPresence.FixedCSRPresence.keys.
Local Notation invalid := FixedCSRGPR.FixedCSRGPR.illegal.
Local Notation active := FixedCSRSelect.FixedCSRSelect.active.
Local Notation register := FixedCSRStateFrame.FixedCSRStateFrame.register.
Local Notation gpr := FixedCSRGPRLayout.FixedCSRGPRLayout.row.
Local Notation writes := FixedCSRGPRLayout.FixedCSRGPRLayout.writes.
Lemma included k : code k \in keys.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma ordinary k : extract 11 10 (code k) <> ones 2.
Proof. destruct k;vm_compute;discriminate. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem held f k : invalid s f -> data s (root k)=data s (register k).
Proof.
 move=> Bad. case Eq:(Store.acc 19671%num s == code k).
 - apply (FixedCSRDecision.FixedCSRDecision.denied snap).
   have Addr:=eqP Eq. destruct Bad as [Priv|[Absent|[Upper _]]]; first exact Priv.
   + by rewrite Addr (included k) in Absent.
   + rewrite Addr in Upper. exact (False_rect _ (ordinary k Upper)).
 - exact (FixedCSRDecision.FixedCSRDecision.missed snap k Eq).
Qed.
Theorem rejected f : active s f=true -> invalid s f ->
 (forall cfg g,row_active cfg s (gpr g)=false) /\
 (forall cfg old_bank rest,apply_rows cfg s old_bank (writes ++ rest)=apply_rows cfg s old_bank rest) /\
 forall k,data s (root k)=data s (register k).
Proof.
 move=> Hit Bad. split.
 - move=> cfg. exact (FixedCSRGPR.FixedCSRGPR.disabled snap cfg f Hit Bad).
 split.
 - move=> cfg val rest. exact (FixedCSRGPR.FixedCSRGPR.skip snap cfg f val rest Hit Bad).
 - move=> k. exact (held f k Bad).
Qed.
End Runtime.
Print Assumptions held.
Print Assumptions rejected.
End FixedCSRReject.
