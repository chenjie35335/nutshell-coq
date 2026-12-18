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
Module CSRPortIFURedirectCause.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits.
Lemma p76463:chain S.table S.base regs 1 76463%num 75916%num [::22994].
Proof. vm_compute;reflexivity. Qed.
Lemma t76463:check_wire S.table S.base 76463%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76460:chain S.table S.base regs 1 76460%num 80781%num [::17805].
Proof. vm_compute;reflexivity. Qed.
Lemma t76460:check_wire S.table S.base 76460%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76462:chain S.table S.base regs 1 76462%num 76942%num [::22564].
Proof. vm_compute;reflexivity. Qed.
Lemma t76462:check_wire S.table S.base 76462%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma m77895:check_node dictionary lo_module_0_stmt_20841.
Proof. vm_compute;reflexivity. Qed.
Lemma m78459:check_node dictionary lo_module_0_stmt_20843.
Proof. vm_compute;reflexivity. Qed.
Lemma m78351:check_node dictionary lo_module_0_stmt_20336.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Definition cause (x:Store.t) :=(~~is_zero (Store.acc 78459%num x) || ~~is_zero (Store.acc 77895%num x)) ||
 ~~is_zero (Store.acc 78351%num x).
Theorem raised : cause s=true ->
 Store.acc 76397%num s=[::true].
Proof.
 move=> On.
 have Ta:=RFJointHazardRedirectTypes.typed snap 77895%num (Fuint 1) ltac:(by left).
 have [Ya [worda [_ Ea]]]:=S.nodes snap _ _ (find_member _ m77895).
 have Wa:size (Store.acc 77895%num s)= 1 by rewrite Ea -Ya Ta T.fit_uint_low size_low.
 have [a Aa]:=bit _ Wa.
 have Tb:=RFJointHazardRedirectTypes.typed snap 78459%num (Fuint 1) ltac:(by right;left).
 have [Yb [wordb [_ Eb]]]:=S.nodes snap _ _ (find_member _ m78459).
 have Wb:size (Store.acc 78459%num s)= 1 by rewrite Eb -Yb Tb T.fit_uint_low size_low.
 have [b Ab]:=bit _ Wb.
 have Tc:=RFJointHazardRedirectTypes.typed snap 78351%num (Fuint 1) ltac:(by right;right;left).
 have [Yc [wordc [_ Ec]]]:=S.nodes snap _ _ (find_member _ m78351).
 have Wc:size (Store.acc 78351%num s)= 1 by rewrite Ec -Yc Tc T.fit_uint_low size_low.
 have [c Ac]:=bit _ Wc.
 have R:Store.acc 76942%num s=[::(b || a) || c].
 { apply (RFJointHazardRedirectOR.values snap a b c).
   constructor;first exact (conj Ta Aa). constructor;first exact (conj Tb Ab).
   constructor;first exact (conj Tc Ac). constructor. }
 rewrite /cause Ab Aa Ac in On.
 have Act:(b || a || c)=true by move:On;destruct a,b,c.
 rewrite Act in R.
 have We:size (Store.acc 76460%num s)= 1 by rewrite (path_value snap _ _ _ _ p76460) T.fit_uint_low size_low.
 have [e Ae]:=bit _ We.
 have Wf:size (Store.acc 76463%num s)= 1 by rewrite (path_value snap _ _ _ _ p76463) T.fit_uint_low size_low.
 have [f Af]:=bit _ Wf.
 have Q:Store.acc 76397%num s=[::f || true || e].
 { apply (RFJointHazardRedirectMux.values snap true e f).
   constructor;first by split;[exact (wire snap _ _ t76462)|rewrite (path_value snap _ _ _ _ p76462) R].
   constructor;first exact (conj (wire snap _ _ t76460) Ae).
   constructor;first exact (conj (wire snap _ _ t76463) Af). constructor. }
 by rewrite Q orbT.
Qed.
End Run.
Print Assumptions raised.
End CSRPortIFURedirectCause.
