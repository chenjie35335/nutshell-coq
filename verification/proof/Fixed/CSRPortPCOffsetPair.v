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
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointBits.
From NutFixed Require Import RFPortJointImmRoutes RFPortJointFormatRef RFPortCSRFormat
 CSRPortPCBitsControl CSRPortPCBitsDirect CSRPortPCBitsJal CSRPortPCBitsCond
 CSRPortPCBitsAlign CSRPortPCNormal RFPortCSRInputs CSRPortDecoderPaths CSRPortQueueRead CSRPortQueuePush.
Module CSRPortPCOffsetPair.
Import CSRRead RFJointImmediate RFJointFormatRef RFCSRFormat CSRPortPCBitsControl.CSRPortPCBitsControl
 CSRPortPCBitsDirect.CSRPortPCBitsDirect CSRPortPCBitsJal.CSRPortPCBitsJal CSRPortPCBitsCond.CSRPortPCBitsCond
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section Ref.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma branches v:branch v ->RFJointBits.good te s v 64 (term74954 s (Store.acc 19145%num s)).
Proof.
 have [A [B [D [E [G H]]]]]:=CSRPortPCBitsCond.CSRPortPCBitsCond.values snap.
 rewrite /branch /ids !inE.
 move=> /orP [/eqP ->|/orP [/eqP ->|/orP [/eqP ->|/orP [/eqP ->|/orP [/eqP ->|/eqP ->]]]]];
 [exact A|exact B|exact D|exact E|exact G|exact H].
Qed.
Lemma reference v packet b:
 eligible v ->arm_at s 64 v ->Store.acc 19145%num s=low 32 b ->
 Store.acc 52564%num s=(if branch v then term85673 packet b else term85669 packet b).
Proof.
 move=> Valid Pick Same.
 have [Live [Sel Jal]]:=CSRPortPCBitsControl.CSRPortPCBitsControl.controls _ _ Valid Pick.
 rewrite (chosen snap v Pick).
 have [J B]:=CSRPortPCBitsAlign.CSRPortPCBitsAlign.compact packet b.
 case K:(branch v).
 - have [_ [Eq _]]:=branches _ K. rewrite K in Sel.
   rewrite Eq Same (CSRPortPCBitsAlign.CSRPortPCBitsAlign.conditional _ packet _ Live Sel (size_low _ _)) B.
   have W:=proj2 (proj2 (branches _ K)).
   rewrite Same (CSRPortPCBitsAlign.CSRPortPCBitsAlign.conditional _ packet _ Live Sel (size_low _ _)) B in W.
   by rewrite -T.fit_uint_low (T.fit_at_width _ _ W).
 unfold eligible in Valid. rewrite K in Valid Sel.
 have E:v=74968%num:=eqP Valid. rewrite E.
 have [_ [Eq W]]:=CSRPortPCBitsJal.CSRPortPCBitsJal.values snap.
 rewrite Eq. rewrite Same (CSRPortPCBitsAlign.CSRPortPCBitsAlign.jal _ packet _ Live Sel (Jal K) (size_low _ _)) J in W |- *.
 by rewrite -T.fit_uint_low (T.fit_at_width _ _ W).
Qed.
End Ref.
Theorem pair {choices phase states state te} (snap:S.snapshot choices phase states state te)
 {phase2 states2 state2 te2} (wb:S.snapshot choices phase2 states2 state2 te2) p v:
 let x:=C.current_values state in let s:=C.current_values state2 in
 let b:=Store.acc (RFCSRFormat.pick p 83858%num 83813%num) x in
 eligible v ->arm_at s 64 v ->Store.acc 19145%num s=low 32 b ->
 extract 1 0 b=[::true;true] ->
 Store.acc (RFCSRFormat.pick p 85433%num 84048%num) x=from_nat 4 (if branch v then 1 else 7) ->
 Store.acc 52564%num s=decoded Immediate p x.
Proof.
 move=> x s b Valid Pick Word Bits Kind.
 have A:=reference wb v x b Valid Pick Word.
 have [J B]:=CSRPortPCBitsDirect.CSRPortPCBitsDirect.values snap p.
 have D:=path_value snap _ _ _ _ (RFCSRInputs.rimm p).
 unfold CSRPortDecoderPaths.CSRPortDecoderPaths.entry in D.
 change (Store.acc 52564%num s=C.fit (Fuint 64) (Store.acc (if p then inputA Immediate else inputB Immediate) x)).
 unfold x in A,Kind |- *. rewrite A D T.fit_idempotent.
 case K:(branch v) in Kind |- *.
 - have [_ [Eq Sz]]:=B.
   rewrite (CSRPortPCNormal.CSRPortPCNormal.immediate1 snap p Kind Bits) Eq.
   by rewrite -T.fit_uint_low T.fit_idempotent (T.fit_at_width _ _ Sz).
 have [_ [Eq Sz]]:=J.
 rewrite (CSRPortPCNormal.CSRPortPCNormal.immediate7 snap p Kind Bits) Eq.
 by rewrite -T.fit_uint_low T.fit_idempotent (T.fit_at_width _ _ Sz).
Qed.
Print Assumptions pair.
End CSRPortPCOffsetPair.
