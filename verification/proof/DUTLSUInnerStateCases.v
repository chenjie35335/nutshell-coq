From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTLSUInnerTransitionView DUTLSUInnerStatePredicates.
Module DUTLSUInnerStateCases.
Module D:=DUTLSUInnerTransitionView.DUTLSUInnerTransitionView.
Module P:=DUTLSUInnerStatePredicates.DUTLSUInnerStatePredicates.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma mode_0 : Store.acc 45243%num(L.lane_store view)=from_nat 2 0 ->
 D.value_45242(L.lane_store view)=if is_zero(Store.acc 45512%num(L.lane_store view)) then (if is_zero(Store.acc 45515%num(L.lane_store view)) then from_nat 2 0 else from_nat 2 1) else from_nat 2 2.
Proof.
 intros Word.
 have Width:size(Store.acc 45243%num(L.lane_store view))= 2 by rewrite Word size_from_nat.
 have [E0 [E1 [E2 E3]]]:=P.state_comparisons view Width.
 rewrite Word in E0. change(Store.acc 45497%num(L.lane_store view)=[::true]) in E0.
 rewrite Word in E1. change(Store.acc 45500%num(L.lane_store view)=[::false]) in E1.
 rewrite Word in E2. change(Store.acc 45503%num(L.lane_store view)=[::false]) in E2.
 rewrite Word in E3. change(Store.acc 45504%num(L.lane_store view)=[::false]) in E3.
 unfold D.value_45242, D.value_45495, D.value_45498, D.value_45501, D.value_45502, D.value_45505, D.value_45499, D.value_45507, D.value_45496, D.value_45511, D.value_45243.
 rewrite ?E0 ?E1 ?E2 ?E3 ?Word. reflexivity.
Qed.
Lemma mode_1 : Store.acc 45243%num(L.lane_store view)=from_nat 2 1 ->
 D.value_45242(L.lane_store view)=if is_zero(Store.acc 45508%num(L.lane_store view)) then (if is_zero(Store.acc 45510%num(L.lane_store view)) then from_nat 2 1 else from_nat 2 0) else from_nat 2 2.
Proof.
 intros Word.
 have Width:size(Store.acc 45243%num(L.lane_store view))= 2 by rewrite Word size_from_nat.
 have [E0 [E1 [E2 E3]]]:=P.state_comparisons view Width.
 rewrite Word in E0. change(Store.acc 45497%num(L.lane_store view)=[::false]) in E0.
 rewrite Word in E1. change(Store.acc 45500%num(L.lane_store view)=[::true]) in E1.
 rewrite Word in E2. change(Store.acc 45503%num(L.lane_store view)=[::false]) in E2.
 rewrite Word in E3. change(Store.acc 45504%num(L.lane_store view)=[::false]) in E3.
 unfold D.value_45242, D.value_45495, D.value_45498, D.value_45501, D.value_45502, D.value_45505, D.value_45499, D.value_45507, D.value_45496, D.value_45511, D.value_45243.
 rewrite ?E0 ?E1 ?E2 ?E3 ?Word. reflexivity.
Qed.
Lemma mode_2 : Store.acc 45243%num(L.lane_store view)=from_nat 2 2 ->
 D.value_45242(L.lane_store view)=if is_zero(Store.acc 45506%num(L.lane_store view)) then from_nat 2 2 else (if is_zero(Store.acc 45304%num(L.lane_store view)) then from_nat 2 0 else from_nat 2 3).
Proof.
 intros Word.
 have Width:size(Store.acc 45243%num(L.lane_store view))= 2 by rewrite Word size_from_nat.
 have [E0 [E1 [E2 E3]]]:=P.state_comparisons view Width.
 rewrite Word in E0. change(Store.acc 45497%num(L.lane_store view)=[::false]) in E0.
 rewrite Word in E1. change(Store.acc 45500%num(L.lane_store view)=[::false]) in E1.
 rewrite Word in E2. change(Store.acc 45503%num(L.lane_store view)=[::true]) in E2.
 rewrite Word in E3. change(Store.acc 45504%num(L.lane_store view)=[::false]) in E3.
 unfold D.value_45242, D.value_45495, D.value_45498, D.value_45501, D.value_45502, D.value_45505, D.value_45499, D.value_45507, D.value_45496, D.value_45511, D.value_45243.
 rewrite ?E0 ?E1 ?E2 ?E3 ?Word. reflexivity.
Qed.
Lemma mode_3 : Store.acc 45243%num(L.lane_store view)=from_nat 2 3 ->
 D.value_45242(L.lane_store view)=from_nat 2 0.
Proof.
 intros Word.
 have Width:size(Store.acc 45243%num(L.lane_store view))= 2 by rewrite Word size_from_nat.
 have [E0 [E1 [E2 E3]]]:=P.state_comparisons view Width.
 rewrite Word in E0. change(Store.acc 45497%num(L.lane_store view)=[::false]) in E0.
 rewrite Word in E1. change(Store.acc 45500%num(L.lane_store view)=[::false]) in E1.
 rewrite Word in E2. change(Store.acc 45503%num(L.lane_store view)=[::false]) in E2.
 rewrite Word in E3. change(Store.acc 45504%num(L.lane_store view)=[::true]) in E3.
 unfold D.value_45242, D.value_45495, D.value_45498, D.value_45501, D.value_45502, D.value_45505, D.value_45499, D.value_45507, D.value_45496, D.value_45511, D.value_45243.
 rewrite ?E0 ?E1 ?E2 ?E3 ?Word. reflexivity.
Qed.
End Actual.
Print Assumptions mode_0.
Print Assumptions mode_2.
End DUTLSUInnerStateCases.
