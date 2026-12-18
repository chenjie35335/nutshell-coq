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
From NutFixed Require Import RFPortCSRInputs RFPortCSRRight.
From NutFixed Require Import RFPortJointSelect RFPortJointBits RFPortJointFormat.
From NutProof Require DUTImmediatePayloadFormats DUTImmediatePayloadExpressions.
From NutFixed Require Import RFPortJointPacket RFPortJointBitsDUT MemoryPayloadPlan MemoryPayloadControl MemoryPayloadWords.
Module MemoryPayloadImmediate.

Import CSRRead RFCSRFormat RFJointSelect CSRPortQueueRead.CSRPortQueueRead
 CSRPortQueuePush.CSRPortQueuePush CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths RFCSRInputs.
Import MemoryPayloadPlan.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary result.
Definition value f:=match f with
 |LI=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i
 |SI=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s
 |Lw=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw
 |Ld=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld
 |Sw=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw
 |Sd=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd
 |Lwsp=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp
 |Ldsp=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp
 |Swsp=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp
 |Sdsp=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp
 end.
Lemma width f b:size (value f b)=64.
Proof. case:f.
 - cbn [value]. rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50211 b).
 - cbn [value]. rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50209 b).
 - cbn [value]. rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50063 b).
 - cbn [value]. rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50061 b).
 - cbn [value]. rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50067 b).
 - cbn [value]. rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50065 b).
 - cbn [value]. rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50075 b).
 - cbn [value]. rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50073 b).
 - cbn [value]. rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50071 b).
 - cbn [value]. rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp_value. exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50069 b).
Qed.
Lemma normalized f b:value f (low 32 b)=value f b.
Proof. case:f.
 - cbn [value]. by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i_payload !RFJointFormat.project.
 - cbn [value]. by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s_payload !RFJointFormat.project.
 - cbn [value]. by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw_payload !RFJointFormat.project.
 - cbn [value]. by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld_payload !RFJointFormat.project.
 - cbn [value]. by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw_payload !RFJointFormat.project.
 - cbn [value]. by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd_payload !RFJointFormat.project.
 - cbn [value]. by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp_payload !RFJointFormat.project.
 - cbn [value]. by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp_payload !RFJointFormat.project.
 - cbn [value]. by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp_payload !RFJointFormat.project.
 - cbn [value]. by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp_payload !RFJointFormat.project.
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma dut p f:RFJointBits.good te s (selected_wire p f) 64 (value f (Store.acc (word p) s)).
Proof.
 case:f.
 - exact (MemoryPayloadWords.payload85679 snap p).
 - exact (MemoryPayloadWords.payload85677 snap p).
 - exact (RFJointBitsDUT.payload85531 snap p).
 - exact (MemoryPayloadWords.payload85529 snap p).
 - exact (MemoryPayloadWords.payload85535 snap p).
 - exact (MemoryPayloadWords.payload85533 snap p).
 - exact (RFJointBitsDUT.payload85543 snap p).
 - exact (MemoryPayloadWords.payload85541 snap p).
 - exact (MemoryPayloadWords.payload85539 snap p).
 - exact (MemoryPayloadWords.payload85537 snap p).
Qed.
Definition path p f a:=
 enabled a (RFJointPacket.branch p)=small f /\
 Store.acc (MemoryPayloadControl.register p (small f)) a=MemoryPayloadControl.value f.
Lemma raw p f:path p f s ->
 Store.acc (RFCSRFormat.pick p 85368%num 83982%num) s=value f (Store.acc (word p) s).
Proof.
 move=> [Cond Have]. have Shift:=MemoryPayloadControl.path snap _ _ Have. unfold MemoryPayloadPlan.branch in Shift.
 have [A V]:=RFJointPacket.linked snap _ _ (compressed_ok p) (RFJointPacket.aliasC p).
 have [B W]:=RFJointPacket.linked snap (normal p) _ (normal_ok p) (RFCSRImmediate.n85459 p).
 have [_ Out]:=CSRRead.mux snap _ _ (Wire (RFCSRFormat.pick p 85478%num 84093%num)) (Some (RFCSRFormat.pick p 85477%num 84092%num)) (RFCSRImmediate.n85350 p) A B.
 have [_ [Data Len]]:=dut p f.
 change (enabled s (RFCSRFormat.pick p 85479%num 84094%num)=MemoryPayloadPlan.small f) in Cond.
 rewrite Out Cond. cbn [field_val arm_val].
 rewrite V W. case H:(MemoryPayloadPlan.small f) in Shift |- *.
 - have [_ Sel]:=RFJointSelect.actual snap _ _ Shift (compressed_ok p).
   rewrite Sel /bus /arm_val Data !low_low //.
   by rewrite -T.fit_uint_low (T.fit_at_width _ _ Len).
 - have [_ Sel]:=RFJointSelect.actual snap _ _ Shift (normal_ok p).
   rewrite Sel /bus /arm_val Data !low_low //.
   by rewrite -T.fit_uint_low (T.fit_at_width _ _ Len).
Qed.
Theorem packet p f : path p f s ->
 decoded Immediate p s=value f (instruction (decoded Instruction p s)).
Proof.
 move=> H. have D:=path_value snap _ _ _ _ (rimm p). rewrite (raw p f H) in D.
 rewrite (word_value snap p). unfold decoded, fitted. unfold entry in D.
 rewrite D /instruction !T.fit_uint_low CSRPortOwnerFlow.CSRPortOwnerFlow.bottom.
 change (low 64 (low 64 (value f (Store.acc (word p) s)))=
    value f (low 32 (low 32 (low 64 (Store.acc (word p) s))))).
 rewrite !normalized (low_low _ (leqnn 64)).
 have Cut:=normalized f (low 64 (Store.acc (word p) s)).
 rewrite (low_low _ (Logic.eq_refl true:32<=64)) normalized in Cut.
 by rewrite -Cut -T.fit_uint_low (T.fit_at_width _ _ (width _ _)).
Qed.
End Runtime.
Print Assumptions packet.
End MemoryPayloadImmediate.
