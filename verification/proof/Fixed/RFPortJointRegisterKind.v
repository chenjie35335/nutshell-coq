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
Module RFJointRegisterKind.
Import RFJointSignature RFJointSignatureMask RFJointWBKind.
Definition outputs:=[::50540%num;50666%num;50800%num;50926%num;51061%num;51185%num;51306%num;51438%num;51559%num;51691%num;51809%num;51932%num;52053%num;57825%num;57950%num;58074%num;58198%num;58323%num;60018%num;60135%num;60252%num;60372%num;60490%num;60607%num;60725%num;60845%num;60963%num;61080%num].
Definition right_shape k:=
 if sink k \in outputs then
   (answer k==Some (from_nat 4 5)) && RFJointSignatureBits.fixes k 1 0 [::true;true]
 else true.
Lemma table : all right_shape columns.
Proof. vm_compute;reflexivity. Qed.
Lemma count : size (filter (fun k=>sink k \in outputs) columns) = 28.
Proof. vm_compute;reflexivity. Qed.
Local Opaque columns outputs.
Section Live.
Context {choices phase states st te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem shaped k :
 List.In k columns -> sink k \in outputs ->
 pattern k (low 32 (Store.acc 83858%num s)) ->
 extract (hi (gate k)) (lo (gate k)) (low 32 (Store.acc 83858%num s))<>bad (gate k) ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true s ->
 Store.acc 85433%num s=from_nat 4 5 /\ extract 1 0 (Store.acc 83858%num s)=[::true;true].
Proof.
 move=> K R Pat Avoid OK.
 have T:=N.all_list_member _ _ _ _ table K. rewrite /right_shape R in T.
 have /andP[/eqP A L]:=T.
 have B:=RFJointSignatureBits.field k 1 0 [::true;true] _ Logic.eq_refl L Pat.
 rewrite RFJointWBEncoding.field in B;last reflexivity. split;last exact B.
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
End RFJointRegisterKind.
