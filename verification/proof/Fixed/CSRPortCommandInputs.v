From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.

From NutProof Require ValueFlowCertificates ImmediatePayloadNodeSemantics.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import RFPortCSRFormat RFPortCSRImmediate.
From NutFixed Require CSRPortDecoderPaths CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortOwnerFlow.
From NutFixed Require Import CSRPortCommandTable RFPortCSRInputs.
From NutProof Require DecoderMaskLift32.
Module CSRPortCommandInputs.
Import RFCSRInputs CSRPortCommandTable.CSRPortCommandTable.
Import CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths RFCSRFormat.
Lemma low_word x:instruction (C.fit (Fuint 64) x)=low 32 x.
Proof.
 unfold instruction. rewrite CSRPortOwnerFlow.CSRPortOwnerFlow.bottom !CSRRead.T.fit_uint_low
   (low_low _ (leqnn 32)).
 exact (low_low _ (Logic.eq_refl true : 32<=64)).
Qed.
Lemma lift c x: compact c=false -> instruction (C.fit (Fuint 64) x)=bits32 c -> matches c x.
Proof.
 move=> Non. rewrite low_word /matches /encoded /bits_mask Non.
 move=> Eq.
 have H:low 64 (ones 32 ++ zeros 32)=ones 32 ++ zeros 32 by vm_compute.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB H.
 have W:size (ones 32)=32 by vm_compute.
 rewrite (DecoderMaskLift32.DecoderMaskLift32.masked64 _ _ (size_low _ _) W)
    (low_low _ (Logic.eq_refl true : 32<=64)).
 have And:=andB1 (low 32 x). rewrite size_low in And.
 by rewrite And Eq.
Qed.
Lemma bits c x: instruction (C.fit (Fuint 64) x)=bits32 c -> extract 1 0 x=[::true;true].
Proof.
 rewrite low_word CSRPortOwnerFlow.CSRPortOwnerFlow.bottom. move=> H.
 have P:=f_equal (low 2) H.
 rewrite (low_low _ (Logic.eq_refl true : 2<=32)) in P.
 by rewrite P;destruct c.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem packet p c : Store.acc (kind p) s=from_nat 4 4 ->
 instruction (C.fit (Fuint 64) (Store.acc (word p) s))=bits32 c ->
 decoded SrcKind p s=[::true] /\ decoded RfSrc p s=zeros 5 /\
 decoded Immediate p s=sext 52 (extract 31 20 (instruction (decoded Instruction p s))).
Proof.
 move=> Kind Code.
 have [K Z]:=RFCSRImmediate.fields snap p Kind.
 have I:=RFCSRImmediate.immediate snap p Kind (bits c _ Code).
 have A:=path_value snap _ _ _ _ (rkind p).
 have B:=path_value snap _ _ _ _ (rsource p).
 have D:=path_value snap _ _ _ _ (rimm p).
 rewrite K in A. rewrite Z in B. rewrite I in D.
 rewrite (word_value snap p).
 unfold decoded, fitted. unfold entry in A,B,D.
 rewrite A B D. split; first reflexivity. split; first reflexivity.
 rewrite projection CSRRead.T.fit_idempotent.
 apply CSRRead.T.fit_at_width. by rewrite size_sext size_extract.
Qed.
End Runtime.
Print Assumptions packet.
End CSRPortCommandInputs.
