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
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortJointBits.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import RFPortJointSignatureExtras.
Module RFJointWBExtras.
Import CSRRead.
Module V:= ValueFlowCertificates.ValueFlowCertificates.
Definition inputs (x:VarOrder.T) (b:bool):=(x,(Fuint 1,[::b])).
Definition mv b:=[::inputs 74003%num b; (74004%num,(Fuint 5,zeros 5))].
Definition mvs:=[::lo_module_0_stmt_28438;lo_module_0_stmt_28439].
Lemma check_mv:all (check_node dictionary) mvs. Proof. vm_compute;reflexivity. Qed.
Lemma value_mv b:V.check_value_target 54835%num [::false] (V.run_value_flow (mv b) mvs).
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma m28436:check_node dictionary lo_module_0_stmt_28436. Proof. vm_compute;reflexivity. Qed.
Lemma m28437:check_node dictionary lo_module_0_stmt_28437. Proof. vm_compute;reflexivity. Qed.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma no_mv:extract 6 2 (Store.acc 19145%num s)=zeros 5 -> Store.acc 54835%num s=[::false].
Proof.
 move=> F. have Nodeb:=S.nodes snap _ _ (find_member lo_module_0_stmt_28436 m28436).
 have A:TE.vtyp 74003%num te=Fuint 1:=proj1 Nodeb.
 have [wb [_ Valb]]:=proj2 Nodeb. rewrite -(proj1 Nodeb) A in Valb.
 have Szb:size (Store.acc 74003%num s) = 1 by rewrite Valb T.fit_uint_low size_low.
 have [b Eq]:=RFJointSignatureExtras.one _ Szb.
 have [Y [Z _]]:=RFJointBits.raw snap 74004%num 19145%num 6 2 m28437.
 rewrite F in Z.
 have Facts:V.frontier_facts te s (mv b).
 { constructor;first exact (conj A Eq). constructor;first exact (conj Y Z). constructor. }
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ check_mv) (value_mv b)).
Qed.
End Run.
Print Assumptions no_mv.
Definition addi b:=[::inputs 73993%num b; (73994%num,(Fuint 5,zeros 5))].
Definition addis:=[::lo_module_0_stmt_28461;lo_module_0_stmt_28462].
Lemma check_addi:all (check_node dictionary) addis. Proof. vm_compute;reflexivity. Qed.
Lemma value_addi b:V.check_value_target 55697%num [::false] (V.run_value_flow (addi b) addis).
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma m28459:check_node dictionary lo_module_0_stmt_28459. Proof. vm_compute;reflexivity. Qed.
Lemma m28460:check_node dictionary lo_module_0_stmt_28460. Proof. vm_compute;reflexivity. Qed.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma no_addi:extract 11 7 (Store.acc 19145%num s)=zeros 5 -> Store.acc 55697%num s=[::false].
Proof.
 move=> F. have Nodeb:=S.nodes snap _ _ (find_member lo_module_0_stmt_28459 m28459).
 have A:TE.vtyp 73993%num te=Fuint 1:=proj1 Nodeb.
 have [wb [_ Valb]]:=proj2 Nodeb. rewrite -(proj1 Nodeb) A in Valb.
 have Szb:size (Store.acc 73993%num s) = 1 by rewrite Valb T.fit_uint_low size_low.
 have [b Eq]:=RFJointSignatureExtras.one _ Szb.
 have [Y [Z _]]:=RFJointBits.raw snap 73994%num 19145%num 11 7 m28460.
 rewrite F in Z.
 have Facts:V.frontier_facts te s (addi b).
 { constructor;first exact (conj A Eq). constructor;first exact (conj Y Z). constructor. }
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ check_addi) (value_addi b)).
Qed.
End Run.
Print Assumptions no_addi.
Definition jalr b:=[::inputs 73980%num b; (73981%num,(Fuint 5,zeros 5))].
Definition jalrs:=[::lo_module_0_stmt_28488;lo_module_0_stmt_28489].
Lemma check_jalr:all (check_node dictionary) jalrs. Proof. vm_compute;reflexivity. Qed.
Lemma value_jalr b:V.check_value_target 56219%num [::false] (V.run_value_flow (jalr b) jalrs).
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma m28486:check_node dictionary lo_module_0_stmt_28486. Proof. vm_compute;reflexivity. Qed.
Lemma m28487:check_node dictionary lo_module_0_stmt_28487. Proof. vm_compute;reflexivity. Qed.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma no_jalr:extract 11 7 (Store.acc 19145%num s)=zeros 5 -> Store.acc 56219%num s=[::false].
Proof.
 move=> F. have Nodeb:=S.nodes snap _ _ (find_member lo_module_0_stmt_28486 m28486).
 have A:TE.vtyp 73980%num te=Fuint 1:=proj1 Nodeb.
 have [wb [_ Valb]]:=proj2 Nodeb. rewrite -(proj1 Nodeb) A in Valb.
 have Szb:size (Store.acc 73980%num s) = 1 by rewrite Valb T.fit_uint_low size_low.
 have [b Eq]:=RFJointSignatureExtras.one _ Szb.
 have [Y [Z _]]:=RFJointBits.raw snap 73981%num 19145%num 11 7 m28487.
 rewrite F in Z.
 have Facts:V.frontier_facts te s (jalr b).
 { constructor;first exact (conj A Eq). constructor;first exact (conj Y Z). constructor. }
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ check_jalr) (value_jalr b)).
Qed.
End Run.
Print Assumptions no_jalr.
End RFJointWBExtras.
