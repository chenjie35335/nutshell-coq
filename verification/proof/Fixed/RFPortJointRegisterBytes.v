From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutProof Require Import ValueFlowTypedTargets TypeFlowCertificates ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortCSRFormat RFPortCSRImmediate RFPortForwardDecode.
From NutFixed Require Import RFPortJointRegisterFields RFPortCSRInputs.
Module RFJointRegisterBytes.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead.
Lemma trim b h l:h-l+1=5 -> h+1<=32 ->
 C.fit (Fuint 5) (extract h l b)=extract h l (low 32 b).
Proof.
 move=> N H.
 have W:size (extract h l b)=5 by rewrite size_extract.
 rewrite (T.fit_at_width _ _ W).
 by rewrite /extract (low_low b H).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Theorem packet {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in
 Store.acc 85433%num s=from_nat 4 5 ->
 extract 1 0 (Store.acc 83858%num s)=[::true;true] ->
 C.fit (Fuint 1) (Store.acc 3349%num s)=[::false] /\
 C.fit (Fuint 5) (Store.acc 3345%num s)=extract 19 15 (low 32 (Store.acc 83858%num s)) /\
 C.fit (Fuint 1) (Store.acc 3348%num s)=[::false] /\
 C.fit (Fuint 5) (Store.acc 3344%num s)=extract 24 20 (low 32 (Store.acc 83858%num s)).
Proof.
 move=> s Tag Pair.
 have [K I]:=RFJointRegisterFields.left snap true Tag Pair.
 have [L J]:=RFJointRegisterFields.right snap true Tag Pair.
 change (Store.acc 3349%num s=[::false]) in K.
 change (Store.acc 3345%num s=extract 19 15 (Store.acc 83858%num s)) in I.
 change (Store.acc 85378%num s=[::false]) in L.
 change (Store.acc 85374%num s=extract 24 20 (Store.acc 83858%num s)) in J.
 have R:=path_value snap _ _ _ _ (RFCSRInputs.rkind true).
 have A:=path_value snap _ _ _ _ (RFCSRInputs.rsource true).
 change (Store.acc 3348%num s=C.fit (Fuint 1) (Store.acc 85378%num s)) in R.
 change (Store.acc 3344%num s=C.fit (Fuint 5) (Store.acc 85374%num s)) in A.
 rewrite K I R A L J ?T.fit_idempotent.
 split;first reflexivity. split;first by apply trim. split;first reflexivity.
 rewrite ?T.fit_idempotent. by apply trim.
Qed.
Print Assumptions packet.
End RFJointRegisterBytes.
