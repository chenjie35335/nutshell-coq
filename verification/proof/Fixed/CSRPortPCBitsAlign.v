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
From NutFixed Require Import RFPortJointFormat CSRPortPCBitsControl CSRPortPCBitsDirect CSRPortPCBitsJal CSRPortPCBitsCond.
Module CSRPortPCBitsAlign.
Import CSRRead CSRPortPCBitsControl.CSRPortPCBitsControl CSRPortPCBitsDirect.CSRPortPCBitsDirect
 CSRPortPCBitsJal.CSRPortPCBitsJal CSRPortPCBitsCond.CSRPortPCBitsCond.
Lemma compact x b:
 term85669 x (low 32 b)=term85669 x b /\ term85673 x (low 32 b)=term85673 x b.
Proof. by rewrite /term85669 /term85673 !RFJointFormat.project. Qed.
Lemma conditional s x b:
 enabled s 11610%num=true ->triggered s=true ->size b=32 ->term74954 s b=term85673 x b.
Proof.
 move=> On T W. unfold triggered,enabled in T. unfold enabled in On.
 rewrite /term74954 On.
 case D64884:(~~is_zero (Store.acc 64884%num s)) in T |- *;last first.
 case D64910:(~~is_zero (Store.acc 64910%num s)) in T |- *;last first.
 case D64936:(~~is_zero (Store.acc 64936%num s)) in T |- *;last first.
 case D64962:(~~is_zero (Store.acc 64962%num s)) in T |- *;last first.
 case D64988:(~~is_zero (Store.acc 64988%num s)) in T |- *;last first.
 case D65014:(~~is_zero (Store.acc 65014%num s)) in T |- *;last first.
 - discriminate T.
 all: do 32 (destruct b as [|? b];first discriminate W).
 all: destruct b;[reflexivity|discriminate W].
Qed.
Lemma jal s x b:
 enabled s 11610%num=true ->triggered s=false ->enabled s 65191%num=true ->
 size b=32 ->term74968 s b=term85669 x b.
Proof.
 move=> On T Live W. unfold triggered,enabled in T. unfold enabled in On,Live.
 rewrite /term74968 On Live.
 case D64884:(~~is_zero (Store.acc 64884%num s)) in T |- *;first discriminate T.
 case D64910:(~~is_zero (Store.acc 64910%num s)) in T |- *;first discriminate T.
 case D64936:(~~is_zero (Store.acc 64936%num s)) in T |- *;first discriminate T.
 case D64962:(~~is_zero (Store.acc 64962%num s)) in T |- *;first discriminate T.
 case D64988:(~~is_zero (Store.acc 64988%num s)) in T |- *;first discriminate T.
 case D65014:(~~is_zero (Store.acc 65014%num s)) in T |- *;first discriminate T.
 do 32 (destruct b as [|? b];first discriminate W).
 destruct b;[reflexivity|discriminate W].
Qed.
Print Assumptions conditional.
Print Assumptions jal.
End CSRPortPCBitsAlign.
