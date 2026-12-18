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
Module RFCSRInputs.
Import CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths RFCSRFormat.
Definition kind p := pick p 85433%num 84048%num.
Lemma rkind (p:bool) : chain S.table S.base CheckerWiring.regs (bits_of SrcKind) (entry p SrcKind) (pick p 85378%num 83992%num)
 (if p then [::15750;13364;11755] else [::15806;13420;13302]).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma rsource (p:bool) : chain S.table S.base CheckerWiring.regs (bits_of RfSrc) (entry p RfSrc) (pick p 85374%num 83988%num)
 (if p then [::15754;13368;11759] else [::15810;13424;13306]).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma rimm (p:bool) : chain S.table S.base CheckerWiring.regs (bits_of Immediate) (entry p Immediate) (pick p 85368%num 83982%num)
 (if p then [::15764;13378;11769] else [::15820;13434;13316]).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma bottom f x : pattern f x -> extract 1 0 x=[::true;true].
Proof.
 move=> /eqP H. have Q:=f_equal (low 2) H.
 have F:low 2 (from_nat 64 (115 + 4096 * f3 f))=[::true;true] by destruct f; vm_compute;reflexivity.
 have M:low 2 (from_nat 64 28799)=ones 2 by vm_compute.
 rewrite F (low_low _ (Logic.eq_refl true : 2<=64)) DecoderMaskProjection.DecoderMaskProjection.low_andB M in Q.
 have And:=andB1 (low 2 x). rewrite size_low in And. rewrite And in Q.
 rewrite CSRPortOwnerFlow.CSRPortOwnerFlow.bottom. exact (Logic.eq_sym Q).
Qed.
Lemma projection x :
 extract 31 20 (instruction (C.fit (Fuint 64) x))=extract 31 20 x.
Proof.
 rewrite /instruction !CSRRead.T.fit_uint_low CSRPortOwnerFlow.CSRPortOwnerFlow.bottom /extract.
 by rewrite (low_low _ (Logic.eq_refl true : 32<=64)) !(low_low _ (leqnn 32)).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem packet p f : Store.acc (kind p) s=from_nat 4 4 ->
 pattern f (Store.acc (word p) s) ->
 decoded SrcKind p s=[::true] /\ decoded RfSrc p s=zeros 5 /\
 decoded Immediate p s=sext 52 (extract 31 20 (instruction (decoded Instruction p s))).
Proof.
 move=> Kind Code.
 have [K Z]:=RFCSRImmediate.fields snap p Kind.
 have I:=RFCSRImmediate.immediate snap p Kind (bottom f _ Code).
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
End RFCSRInputs.
