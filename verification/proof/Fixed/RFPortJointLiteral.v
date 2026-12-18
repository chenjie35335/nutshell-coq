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
From NutFixed Require Import RFPortJointFormat RFPortJointFormatRef RFPortJointUpper.
Module RFJointLiteral.
Module Y:=RFJointFormat.
Module U:=RFJointUpper.
Import RFJointFormatRef.
Inductive selected s : Y.code -> VarOrder.T -> Prop :=
| word : arm_at s 64 74864%num -> selected s Y.CI 52564%num
| andi : arm_at s 64 74874%num -> selected s Y.LI 52564%num
| li : arm_at s 64 74882%num -> selected s Y.LI 52564%num
| stack4 : selected s Y.SP4 55636%num
| stack : selected s Y.SP 55675%num
| direct : selected s Y.CI 55809%num
| lw : arm_at s 64 74894%num -> selected s Y.LW 52564%num
| lwsp : arm_at s 64 74898%num -> selected s Y.LWSP 52564%num
| auipc : arm_at s 64 74970%num -> U.active s -> selected s Y.Upper 52564%num
| lui : arm_at s 64 74969%num -> CSRRead.enabled s 65445%num=true -> selected s Y.Upper 52564%num.
Definition shift s:=arm_at s 6 74876%num \/ arm_at s 6 74878%num \/ arm_at s 6 74880%num.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem actual k x : size (Store.acc 19145%num s)=32 ->
 selected s k x -> Store.acc x s=Y.value k (Store.acc 19145%num s).
Proof.
 move=> Size [H|H|H| | | |H|H|H Live|H B].
 - exact (f74864 snap Size H).
 - exact (f74874 snap Size H).
 - exact (f74882 snap Size H).
 - exact (f55636 snap Size).
 - exact (f55675 snap Size).
 - exact (f55809 snap Size).
 - exact (f74894 snap Size H).
 - exact (f74898 snap Size H).
 - have [_ [V L]]:=U.payload snap _ _ _ _ _ Live U.first.
   by rewrite (chosen snap _ H) V -CSRRead.T.fit_uint_low (CSRRead.T.fit_at_width _ _ L).
 - have Live:U.active s. { split;first exact (proj1 H). by rewrite B orbT. }
   rewrite (chosen snap _ H) (U.tail snap Live B).
   rewrite -CSRRead.T.fit_uint_low. exact (CSRRead.T.fit_at_width _ _ (Y.width Y.Upper (Store.acc 19145%num s))).
Qed.
Theorem amount:size (Store.acc 19145%num s)=32 -> shift s ->
 low 6 (Store.acc 52564%num s)=low 6 (Y.value Y.LI (Store.acc 19145%num s)).
Proof.
 move=> Size [H|[H|H]].
 - exact (f74876 snap Size H).
 - exact (f74878 snap Size H).
 - exact (f74880 snap Size H).
Qed.
End Run.
Print Assumptions actual.
Print Assumptions amount.
End RFJointLiteral.
