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
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenQuietTypes RFPortJointTokenExitTypes
 RFPortJointTokenIdle RFPortJointTokenRelease.
Module RFJointTokenExitFacts.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish.
Lemma t4298:check_wire S.table S.base 4298%num 3.
Proof. vm_compute;reflexivity. Qed.
Lemma m5243:check_node dictionary lo_module_0_stmt_97477.
Proof. vm_compute;reflexivity. Qed.
Lemma m4953:check_node dictionary lo_module_0_stmt_97988.
Proof. vm_compute;reflexivity. Qed.
Lemma m4954:check_node dictionary lo_module_0_stmt_97987.
Proof. vm_compute;reflexivity. Qed.
Lemma m4936:check_node dictionary lo_module_0_stmt_97397.
Proof. vm_compute;reflexivity. Qed.
Lemma m4947:check_node dictionary lo_module_0_stmt_97646.
Proof. vm_compute;reflexivity. Qed.
Lemma m4299:check_node dictionary lo_module_0_stmt_97641.
Proof. vm_compute;reflexivity. Qed.
Lemma m4301:check_node dictionary lo_module_0_stmt_97611.
Proof. vm_compute;reflexivity. Qed.
Lemma m5059:check_node dictionary lo_module_0_stmt_97510.
Proof. vm_compute;reflexivity. Qed.
Lemma exclusivity (n: nat) (other:bits):
 C.fit (Fuint 1) [:: zext n [::false;false;true] == other]=[::true] ->
 is_zero (C.fit (Fuint 1) [::zext n [::false;true;false] == other])=true.
Proof.
 case C1:(_ == other);last by discriminate.
 move/eqP:C1=> <-. have Ne:zext n [::false;true;false] <> zext n [::false;false;true] by discriminate.
 by case C2:(_ == _);first move/eqP:C2.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma b5243:TE.vtyp 5243%num te=Fuint 1 /\ exists b,Store.acc 5243%num s=[::b].
Proof.
 have Y:=RFJointTokenExitTypes.typed snap 5243%num (Fuint 1) ltac:(unfold RFJointTokenExitTypes.targets;cbn [List.In];tauto).
 have [Ty [word [_ E0]]]:=S.nodes snap _ _ (find_member _ m5243).
 split;first exact Y. apply bit. by rewrite E0 -Ty Y T.fit_uint_low size_low.
Qed.
Lemma b4953:TE.vtyp 4953%num te=Fuint 1 /\ exists b,Store.acc 4953%num s=[::b].
Proof.
 have Y:=RFJointTokenExitTypes.typed snap 4953%num (Fuint 1) ltac:(unfold RFJointTokenExitTypes.targets;cbn [List.In];tauto).
 have [Ty [word [_ E0]]]:=S.nodes snap _ _ (find_member _ m4953).
 split;first exact Y. apply bit. by rewrite E0 -Ty Y T.fit_uint_low size_low.
Qed.
Lemma b4936:TE.vtyp 4936%num te=Fuint 1 /\ exists b,Store.acc 4936%num s=[::b].
Proof.
 have Y:=RFJointTokenQuietTypes.typed snap 4936%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have [Ty [word [_ E0]]]:=S.nodes snap _ _ (find_member _ m4936).
 split;first exact Y. apply bit. by rewrite E0 -Ty Y T.fit_uint_low size_low.
Qed.
Lemma b4299:TE.vtyp 4299%num te=Fuint 1 /\ exists b,Store.acc 4299%num s=[::b].
Proof.
 have Y:=RFJointTokenQuietTypes.typed snap 4299%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have [Ty [word [_ E0]]]:=S.nodes snap _ _ (find_member _ m4299).
 split;first exact Y. apply bit. by rewrite E0 -Ty Y T.fit_uint_low size_low.
Qed.
Lemma b4301:TE.vtyp 4301%num te=Fuint 1 /\ exists b,Store.acc 4301%num s=[::b].
Proof.
 have Y:=RFJointTokenQuietTypes.typed snap 4301%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have [Ty [word [_ E0]]]:=S.nodes snap _ _ (find_member _ m4301).
 split;first exact Y. apply bit. by rewrite E0 -Ty Y T.fit_uint_low size_low.
Qed.
Lemma t4954:TE.vtyp 4954%num te=Fuint 1.
Proof. exact (proj1 (S.nodes snap _ _ (find_member _ m4954))). Qed.
Lemma exclusive: Store.acc 4953%num s=[::true] -> is_zero (Store.acc 5059%num s)=true.
Proof.
 have [_ A]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4953)) Logic.eq_refl.
 have [_ B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5059)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in A.
 rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (wire snap _ _ t4298) in A B.
 rewrite A B. cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite (maxnC (size (Store.acc 4298%num s))) eq_sym.
 exact (exclusivity (maxn 3 (size (Store.acc 4298%num s))-3)
  (zext (maxn 3 (size (Store.acc 4298%num s))-size (Store.acc 4298%num s)) (Store.acc 4298%num s))).
Qed.
End Run.
Print Assumptions exclusive.
End RFJointTokenExitFacts.
