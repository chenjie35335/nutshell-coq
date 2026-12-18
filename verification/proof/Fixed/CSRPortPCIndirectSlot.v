From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts DecoderMaskProjection.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointBits.
From NutFixed Require Import RFPortJointImmRoutes RFPortJointFormatRef.
From NutFixed Require Import CSRPortPCPattern CSRPortPCDestination.
Module CSRPortPCIndirectSlot.
Import CSRRead CSRPortPCDestination.CSRPortPCDestination CSRPortPCPattern.CSRPortPCPattern.
Definition ready s k:=match k with
 |Indirect=>enabled s 65038%num |Call=>enabled s 56219%num |Jump=>enabled s 56241%num |_=>true end.
Lemma safe s n p q: (enabled s n=true -> ready s p) ->ready s q ->ready s (choose s n p q).
Proof. rewrite /enabled /choose. case:(is_zero _);first by []. by move=> P _;apply P. Qed.
Theorem actual s:ready s (route s).
Proof.
 have PHere:ready s Here by reflexivity.
 have POffset:ready s Offset by reflexivity.
 have PSupervisor:ready s Supervisor by reflexivity.
 have PMachine:ready s Machine by reflexivity.
 pose g65261:=choose s 65265%num Offset Here.
 have Pg65261:ready s g65261:=safe s 65265%num Offset Here (fun _=>POffset) PHere.
 pose g65109:=choose s 65191%num g65261 Here.
 have Pg65109:ready s g65109:=safe s 65191%num g65261 Here (fun _=>Pg65261) PHere.
 pose g65110:=choose s 65116%num Indirect g65109.
 pose g65017:=choose s 65038%num g65110 g65109.
 have P65110:enabled s 65038%num=true ->ready s g65110.
 { move=> H. exact (safe s 65116%num Indirect g65109 (fun _=>H) Pg65109). }
 have Pg65017:ready s g65017:=safe s 65038%num g65110 g65109 (P65110) Pg65109.
 pose g65030:=choose s 65032%num Offset g65017.
 have Pg65030:ready s g65030:=safe s 65032%num Offset g65017 (fun _=>POffset) Pg65017.
 pose g65018:=choose s 65028%num g65030 g65017.
 have Pg65018:ready s g65018:=safe s 65028%num g65030 g65017 (fun _=>Pg65030) Pg65017.
 pose g64991:=choose s 65014%num g65018 g65017.
 have Pg64991:ready s g64991:=safe s 65014%num g65018 g65017 (fun _=>Pg65018) Pg65017.
 pose g65006:=choose s 65008%num Offset g64991.
 have Pg65006:ready s g65006:=safe s 65008%num Offset g64991 (fun _=>POffset) Pg64991.
 pose g64992:=choose s 65004%num g65006 g64991.
 have Pg64992:ready s g64992:=safe s 65004%num g65006 g64991 (fun _=>Pg65006) Pg64991.
 pose g64965:=choose s 64988%num g64992 g64991.
 have Pg64965:ready s g64965:=safe s 64988%num g64992 g64991 (fun _=>Pg64992) Pg64991.
 pose g64980:=choose s 64982%num Offset g64965.
 have Pg64980:ready s g64980:=safe s 64982%num Offset g64965 (fun _=>POffset) Pg64965.
 pose g64966:=choose s 64978%num g64980 g64965.
 have Pg64966:ready s g64966:=safe s 64978%num g64980 g64965 (fun _=>Pg64980) Pg64965.
 pose g64939:=choose s 64962%num g64966 g64965.
 have Pg64939:ready s g64939:=safe s 64962%num g64966 g64965 (fun _=>Pg64966) Pg64965.
 pose g64954:=choose s 64956%num Offset g64939.
 have Pg64954:ready s g64954:=safe s 64956%num Offset g64939 (fun _=>POffset) Pg64939.
 pose g64940:=choose s 64952%num g64954 g64939.
 have Pg64940:ready s g64940:=safe s 64952%num g64954 g64939 (fun _=>Pg64954) Pg64939.
 pose g64913:=choose s 64936%num g64940 g64939.
 have Pg64913:ready s g64913:=safe s 64936%num g64940 g64939 (fun _=>Pg64940) Pg64939.
 pose g64928:=choose s 64930%num Offset g64913.
 have Pg64928:ready s g64928:=safe s 64930%num Offset g64913 (fun _=>POffset) Pg64913.
 pose g64914:=choose s 64926%num g64928 g64913.
 have Pg64914:ready s g64914:=safe s 64926%num g64928 g64913 (fun _=>Pg64928) Pg64913.
 pose g64887:=choose s 64910%num g64914 g64913.
 have Pg64887:ready s g64887:=safe s 64910%num g64914 g64913 (fun _=>Pg64914) Pg64913.
 pose g64902:=choose s 64904%num Offset g64887.
 have Pg64902:ready s g64902:=safe s 64904%num Offset g64887 (fun _=>POffset) Pg64887.
 pose g64888:=choose s 64900%num g64902 g64887.
 have Pg64888:ready s g64888:=safe s 64900%num g64902 g64887 (fun _=>Pg64902) Pg64887.
 pose g56273:=choose s 64884%num g64888 g64887.
 have Pg56273:ready s g56273:=safe s 64884%num g64888 g64887 (fun _=>Pg64888) Pg64887.
 pose g56258:=choose s 56275%num Offset g56273.
 have Pg56258:ready s g56258:=safe s 56275%num Offset g56273 (fun _=>POffset) Pg56273.
 pose g56239:=choose s 56254%num Offset g56258.
 have Pg56239:ready s g56239:=safe s 56254%num Offset g56258 (fun _=>POffset) Pg56258.
 pose g56223:=choose s 56241%num Jump g56239.
 have Pg56223:ready s g56223:=safe s 56241%num Jump g56239 (fun H=>H) Pg56239.
 pose g56161:=choose s 56219%num Call g56223.
 have Pg56161:ready s g56161:=safe s 56219%num Call g56223 (fun H=>H) Pg56223.
 pose g56162:=choose s 56178%num Offset g56161.
 have Pg56162:ready s g56162:=safe s 56178%num Offset g56161 (fun _=>POffset) Pg56161.
 pose g56104:=choose s 56163%num g56162 g56161.
 have Pg56104:ready s g56104:=safe s 56163%num g56162 g56161 (fun _=>Pg56162) Pg56161.
 pose g56105:=choose s 56121%num Offset g56104.
 have Pg56105:ready s g56105:=safe s 56121%num Offset g56104 (fun _=>POffset) Pg56104.
 pose g45342:=choose s 56106%num g56105 g56104.
 have Pg45342:ready s g45342:=safe s 56106%num g56105 g56104 (fun _=>Pg56105) Pg56104.
 pose g45343:=choose s 45354%num g45342 Supervisor.
 have Pg45343:ready s g45343:=safe s 45354%num g45342 Supervisor (fun _=>Pg45342) PSupervisor.
 pose g45113:=choose s 45344%num g45343 g45342.
 have Pg45113:ready s g45113:=safe s 45344%num g45343 g45342 (fun _=>Pg45343) Pg45342.
 pose g45114:=choose s 45128%num Machine g45113.
 have Pg45114:ready s g45114:=safe s 45128%num Machine g45113 (fun _=>PMachine) Pg45113.
 pose g19528:=choose s 45115%num g45114 g45113.
 have Pg19528:ready s g19528:=safe s 45115%num g45114 g45113 (fun _=>Pg45114) Pg45113.
 exact Pg19528.
Qed.
Print Assumptions actual.
End CSRPortPCIndirectSlot.
