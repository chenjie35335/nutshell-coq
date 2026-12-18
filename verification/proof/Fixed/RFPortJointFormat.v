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
From NutProof Require Import DUTImmediatePayloadFormats.
From NutFixed Require Import RFPortJointBits RFPortCSRFormat.
From NutFixed Require Import RFPortJointBitsDUT RFPortJointBitsRef.
Module RFJointFormat.
Import CSRRead RFCSRFormat RFJointBits.
Module F:=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Module D:=RFJointBitsDUT.
Module R:=RFJointBitsRef.
Inductive code:=CI|LI|UI|SP|SP4|LW|LWSP|Upper.
Definition value f:=match f with
 | CI=>F.rvc_addi|LI=>F.rvc_li|UI=>F.rvc_lui|SP=>F.rvc_addi16sp|SP4=>F.rvc_addi4spn
 | LW=>F.rvc_lw|LWSP=>F.rvc_lwsp|Upper=>F.normal_u end.
Definition field p f:=match f with
 | CI=>pick p 85519%num 84134%num | LI=>pick p 85523%num 84138%num
 | UI=>pick p 85521%num 84136%num | SP=>pick p 85517%num 84132%num
 | SP4=>pick p 85515%num 84130%num | LW=>pick p 85531%num 84146%num
 | LWSP=>pick p 85543%num 84158%num | Upper=>pick p 85671%num 84286%num end.
Definition encoded p:=pick p 83858%num 83813%num.
Theorem dut {choices phase states state te} (snap:S.snapshot choices phase states state te) p f:
 good te (C.current_values state) (field p f) 64 (value f (Store.acc (encoded p) (C.current_values state))).
Proof.
 case:f.
 - exact (D.payload85519 snap p).
 - exact (D.payload85523 snap p).
 - exact (D.payload85521 snap p).
 - exact (D.payload85517 snap p).
 - exact (D.payload85515 snap p).
 - exact (D.payload85531 snap p).
 - exact (D.payload85543 snap p).
 - exact (D.payload85671 snap p).
Qed.
Lemma width f b:size (value f b)=64.
Proof. case:f.
 - cbn [value]. rewrite -F.rvc_addi_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50051 b).
 - cbn [value]. rewrite -F.rvc_li_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50055 b).
 - cbn [value]. rewrite -F.rvc_lui_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50053 b).
 - cbn [value]. rewrite -F.rvc_addi16sp_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50049 b).
 - cbn [value]. rewrite -F.rvc_addi4spn_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50047 b).
 - cbn [value]. rewrite -F.rvc_lw_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50063 b).
 - cbn [value]. rewrite -F.rvc_lwsp_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50075 b).
 - cbn [value]. rewrite -F.normal_u_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50203 b).
Qed.
Lemma project hi lo b : hi<32 -> extract hi lo (low 32 b)=extract hi lo b.
Proof. move=> Lt. have H:hi+1<=32 by rewrite addn1. by rewrite /extract (low_low _ H). Qed.
Lemma normalized f b : value f (low 32 b)=value f b.
Proof. case:f.
 - cbn [value]. by rewrite /F.rvc_addi /F.rvc_addi_payload !project.
 - cbn [value]. by rewrite /F.rvc_li /F.rvc_li_payload !project.
 - cbn [value]. by rewrite /F.rvc_lui /F.rvc_lui_payload !project.
 - cbn [value]. by rewrite /F.rvc_addi16sp /F.rvc_addi16sp_payload !project.
 - cbn [value]. by rewrite /F.rvc_addi4spn /F.rvc_addi4spn_payload !project.
 - cbn [value]. by rewrite /F.rvc_lw /F.rvc_lw_payload !project.
 - cbn [value]. by rewrite /F.rvc_lwsp /F.rvc_lwsp_payload !project.
 - cbn [value]. by rewrite /F.normal_u /F.normal_u_payload !project.
Qed.
Lemma aligned74864 b : size b=32 -> R.term74864 b=(value CI b).
Proof.
 move=> Size. change (R.term74864 b=(D.IF.rvc_addi b)).
 rewrite -D.format85519. do 32 (destruct b as [|? b];first discriminate Size).
 destruct b;[reflexivity|discriminate Size].
Qed.
Lemma aligned74874 b : size b=32 -> R.term74874 b=(value LI b).
Proof.
 move=> Size. change (R.term74874 b=(D.IF.rvc_li b)).
 rewrite -D.format85523. do 32 (destruct b as [|? b];first discriminate Size).
 destruct b;[reflexivity|discriminate Size].
Qed.
Lemma aligned74882 b : size b=32 -> R.term74882 b=(value LI b).
Proof.
 move=> Size. change (R.term74882 b=(D.IF.rvc_li b)).
 rewrite -D.format85523. do 32 (destruct b as [|? b];first discriminate Size).
 destruct b;[reflexivity|discriminate Size].
Qed.
Lemma aligned55636 b : size b=32 -> R.term55636 b=(value SP4 b).
Proof.
 move=> Size. change (R.term55636 b=(D.IF.rvc_addi4spn b)).
 rewrite -D.format85515. do 32 (destruct b as [|? b];first discriminate Size).
 destruct b;[reflexivity|discriminate Size].
Qed.
Lemma aligned55675 b : size b=32 -> R.term55675 b=(value SP b).
Proof.
 move=> Size. change (R.term55675 b=(D.IF.rvc_addi16sp b)).
 rewrite -D.format85517. do 32 (destruct b as [|? b];first discriminate Size).
 destruct b;[reflexivity|discriminate Size].
Qed.
Lemma aligned55809 b : size b=32 -> R.term55809 b=(value CI b).
Proof.
 move=> Size. change (R.term55809 b=(D.IF.rvc_addi b)).
 rewrite -D.format85519. do 32 (destruct b as [|? b];first discriminate Size).
 destruct b;[reflexivity|discriminate Size].
Qed.
Lemma aligned74894 b : size b=32 -> R.term74894 b=(value LW b).
Proof.
 move=> Size. change (R.term74894 b=(D.IF.rvc_lw b)).
 rewrite -D.format85531. do 32 (destruct b as [|? b];first discriminate Size).
 destruct b;[reflexivity|discriminate Size].
Qed.
Lemma aligned74898 b : size b=32 -> R.term74898 b=(value LWSP b).
Proof.
 move=> Size. change (R.term74898 b=(D.IF.rvc_lwsp b)).
 rewrite -D.format85543. do 32 (destruct b as [|? b];first discriminate Size).
 destruct b;[reflexivity|discriminate Size].
Qed.
Lemma aligned74876 b : size b=32 -> R.term74876 b=low 6 (value LI b).
Proof.
 move=> Size. change (R.term74876 b=low 6 (D.IF.rvc_li b)).
 rewrite -D.format85523. do 32 (destruct b as [|? b];first discriminate Size).
 destruct b;[destruct b12;reflexivity|discriminate Size].
Qed.
Print Assumptions dut.
Print Assumptions aligned74876.
End RFJointFormat.
