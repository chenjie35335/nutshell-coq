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
From NutFixed Require Import RFPortJointEntry.
From NutFixed Require Import RFPortJointMulInput RFPortJointMulArm RFPortJointMulFun
 RFPortJointMulReady RFPortJointMulStart RFPortJointMulActive RFPortJointMulAccept RFPortJointMulSelect RFPortJointMulEX.
Module RFJointMulSignals.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Definition valid (s:Store.t):=(Store.acc 8367%num s == from_nat 3 2) &&
 (lsb (Store.acc 8409%num s) && ~~lsb (Store.acc 8351%num s)).
Definition division (s:Store.t):=nth false (Store.acc 76045%num s) 2.
Definition wants s:=valid s && ~~division s.
Definition request s b:=~~b && wants s.
Definition occupied s b d:=~~d && (wants s || b).
Lemma once q:C.fit (Fuint 1) [::q]=[::q].
Proof. by case:q. Qed.
Lemma node: check_node dictionary lo_module_0_stmt_19131.
Proof. vm_compute; reflexivity. Qed.
Lemma div_type: check_wire S.table S.base 79635%num 1.
Proof. vm_compute; reflexivity. Qed.
Lemma intermediate:check_node dictionary lo_module_0_stmt_18621.
Proof. vm_compute;reflexivity. Qed.
Lemma busy_type: check_node dictionary lo_module_0_stmt_18622.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma input:Store.acc 76049%num s=[::valid s].
Proof.
 rewrite (path_value snap _ _ _ _ RFJointMulArm.p76049)
 (RFJointMulInput.actual snap (w8367 snap) (w8409 snap) (w8351 snap)). exact (once _).
Qed.
Lemma width:size (Store.acc 76045%num s) = 7.
Proof. by rewrite (path_value snap _ _ _ _ RFJointMulFun.p76045) T.fit_uint_low size_low. Qed.
Lemma arm: Store.acc 79617%num s=[::wants s].
Proof.
 have A:size (Store.acc 76049%num s) = 1 by rewrite input.
 rewrite (path_value snap _ _ _ _ RFJointMulStart.p79617) (RFJointMulArm.actual snap A width) input.
 exact (once _).
Qed.
Lemma ready b: Store.acc 80104%num s=[::b] -> Store.acc 79637%num s=[::~~b].
Proof.
 move=> B. have A:size (Store.acc 80104%num s) = 1 by rewrite B.
 rewrite (path_value snap _ _ _ _ RFJointMulStart.p79637) (RFJointMulReady.actual snap A) B.
 exact (once _).
Qed.
Lemma launch b:Store.acc 80104%num s=[::b] -> Store.acc 80109%num s=[::request s b].
Proof.
 move=> B. have Z:=ready b B.
 have A:size (Store.acc 79637%num s) = 1 by rewrite Z.
 have D:size (Store.acc 79617%num s) = 1 by rewrite arm.
 by rewrite (RFJointMulStart.actual snap A D) Z arm.
Qed.
Lemma active b d:Store.acc 80104%num s=[::b] -> Store.acc 80106%num s=[::d] ->
 TE.vtyp 80103%num te=Fuint 1 /\ Store.acc 80103%num s=[::occupied s b d].
Proof.
 move=> B D. have Q:Store.acc 79627%num s=[::d] by rewrite (path_value snap _ _ _ _ RFJointMulActive.p79627) D once.
 have Y:=proj1 (S.nodes snap _ _ (find_member _ busy_type)).
 cbn [LoFirrtl.type_of_fexpr] in Y.
 have A:size (Store.acc 80104%num s) = 1 by rewrite B.
 have L:size (Store.acc 79627%num s) = 1 by rewrite Q.
 have J:size (Store.acc 79617%num s) = 1 by rewrite arm.
 have P:=RFJointMulActive.actual snap L J A.
 split;last by rewrite P B Q arm.
 have E:=proj1 (S.nodes snap _ _ (find_member _ intermediate)).
 cbn [LoFirrtl.type_of_fexpr] in E. rewrite (wire snap _ _ RFJointMulReady.t80104) in E.
 rewrite E in Y. exact Y.
Qed.
End Run.
Print Assumptions launch.
Print Assumptions active.
End RFJointMulSignals.
