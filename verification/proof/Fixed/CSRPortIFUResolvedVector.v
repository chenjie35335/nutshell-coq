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
From NutFixed Require Import RFPortJointHazardRedirectTypes RFPortJointHazardRedirectOR RFPortJointHazardRedirectMux CSRPortData.
From NutFixed Require Import CSRPortIFURedirectCause.
Module CSRPortIFUResolvedVector.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits.
Lemma p76477:chain S.table S.base regs 39 76477%num 76528%num [::22992].
Proof. vm_compute;reflexivity. Qed.
Lemma t76477:check_wire S.table S.base 76477%num 39.
Proof. vm_compute;reflexivity. Qed.
Lemma p76481:chain S.table S.base regs 39 76481%num 76943%num [::22562].
Proof. vm_compute;reflexivity. Qed.
Lemma t76481:check_wire S.table S.base 76481%num 39.
Proof. vm_compute;reflexivity. Qed.
Lemma p76480:chain S.table S.base regs 39 76480%num 80782%num [::17803].
Proof. vm_compute;reflexivity. Qed.
Lemma t76480:check_wire S.table S.base 76480%num 39.
Proof. vm_compute;reflexivity. Qed.
Lemma m76476:check_node dictionary lo_module_0_stmt_23046.
Proof. vm_compute;reflexivity. Qed.
Lemma m76399:check_node dictionary lo_module_0_stmt_23049.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem target:
 Store.acc 76399%num s=
 (if ~~is_zero (Store.acc 76463%num s) then C.fit (Fuint 39) (Store.acc 76528%num s)
 else if ~~is_zero (Store.acc 76462%num s) then C.fit (Fuint 39) (Store.acc 76943%num s)
 else C.fit (Fuint 39) (Store.acc 80782%num s)).
Proof.
 have [A X]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m76476)) Logic.eq_refl.
 have [_ Y]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m76399)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in X. rewrite T.value_mux !T.value_ref in Y. cbn [LoFirrtl.type_of_fexpr] in A,X,Y.
 rewrite (wire snap _ _ t76481) (wire snap _ _ t76480) in A,X.
 have Ty:TE.vtyp 76476%num te=Fuint 39:=A. rewrite (wire snap _ _ t76477) Ty in Y.
 change (Store.acc 76476%num s = C.fit (Fuint 39) (if ~~is_zero (Store.acc 76462%num s)
  then zext 0 (Store.acc 76481%num s) else zext 0 (Store.acc 76480%num s))) in X.
 change (Store.acc 76399%num s = C.fit (Fuint 39) (if ~~is_zero (Store.acc 76463%num s)
  then zext 0 (Store.acc 76477%num s) else zext 0 (Store.acc 76476%num s))) in Y.
 rewrite Y X !zext0 (path_value snap _ _ _ _ p76477) (path_value snap _ _ _ _ p76481)
   (path_value snap _ _ _ _ p76480).
 by case:(is_zero (Store.acc 76463%num s));case:(is_zero (Store.acc 76462%num s));rewrite !T.fit_idempotent.
Qed.
End Run.
Print Assumptions target.
End CSRPortIFUResolvedVector.
