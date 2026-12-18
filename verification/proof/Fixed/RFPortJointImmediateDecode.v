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
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask RFPortJointField.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import RFPortJointWBMatch RFPortJointWBTable RFPortJointWBExtras RFPortJointSignatureExtras RFPortJointWBPriority CSRPortDecoderTable.
From NutFixed Require Import CSRPortPriority RFPortJointWBSkip CSRPortDecoderFault CSRPortDecoderOverride CSRPortDecoderPaths.
From NutFixed Require Import RFPortJointWBKind RFPortJointSignatureBits RFPortJointWBEncoding.
From NutFixed Require Import RFPortJointRegisterKind RFPortJointRegisterTags RFPortJointImmFlag RFPortJointImmValue RFPortJointRS1Mux RFPortJointDestFull RFPortJointDestinationPick.
From NutFixed Require Import RFPortJointImmediateTags RFPortJointRegisterOverride CSRPortQueueRead CSRPortQueuePush.
Module RFJointImmediateDecode.
Import RFJointSignature RFJointSignatureMask RFJointWBKind RFJointImmediateTags CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque columns outputs.
Section Live.
Context {choices phase states st te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem shaped k :
 List.In k columns -> sink k \in outputs ->
 pattern k (low 32 (Store.acc 83858%num s)) ->
 extract (hi (gate k)) (lo (gate k)) (low 32 (Store.acc 83858%num s))<>bad (gate k) ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true s ->
 Store.acc 85433%num s=from_nat 4 4 /\ extract 1 0 (Store.acc 83858%num s)=[::true;true] /\
 decoded FunctionalUnit true s=from_nat 3 0 /\
 decoded Op true s=from_nat 7 (op (sink k)).
Proof.
 move=> K R Pat Avoid OK.
 have T:=N.all_list_member _ _ _ _ table K. rewrite /properties R in T.
 have /andP[/eqP A /andP[L /andP[/eqP U /andP[/eqP F /andP[W /andP[/eqP Zero _]]]]]]:=T.
 have Unit:=RFJointRegisterTags.unit snap k _ K Pat Avoid U.
 have Op0:=RFJointRegisterTags.operation snap k _ K Pat Avoid F.
 have G:=RFJointRegisterOverride.controls snap true _ Logic.eq_refl W.
 rewrite Zero in G.
 have Args:=G Unit Op0 OK.
 have B:=RFJointSignatureBits.field k 1 0 [::true;true] _ Logic.eq_refl L Pat.
 rewrite RFJointWBEncoding.field in B;last reflexivity. split;last exact (conj B Args).
 have [Free _]:=CSRPortDecoderFault.CSRPortDecoderFault.normal snap true OK.
 have TK : TE.vtyp 86126%num te = Fuint 4 by apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have Kind:=RFJointWBKind.raw snap k _ K Pat Avoid A.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member true lo_module_0_stmt_10955 ltac:(by left))) Logic.eq_refl.

 rewrite value_mux !value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite TK Kind in V.
 change (is_zero (Store.acc 86127%num s)=true) in Free.
 by rewrite Free in V.
Qed.
End Live.
Print Assumptions shaped.
End RFJointImmediateDecode.
