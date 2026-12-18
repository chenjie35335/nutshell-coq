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
From NutFixed Require Import RFPortJointWBEnable CSRPortIdleControl RFPortJointHazardSilent CSRPortData.
From NutFixed Require Import RFPortJointHazardFault.
Module CSRPortIFUFaultPage.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointHazardFault.
Lemma p76059local:chain S.table S.base regs 1 76059%num 1049%num [::23524;94118;102458].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem silent:Store.acc 76059%num s=[::false] ->
 Store.acc 78344%num s=[::false] /\ Store.acc 78342%num s=[::false].
Proof.
 move=> No.
 have Y:=RFJointPageTypes.typed snap 3698%num (Fuint 1) (or_introl Logic.eq_refl).
 have [Ty [word [_ E0]]]:=S.nodes snap _ _ (find_member _ m3698).
 have W:size (Store.acc 3698%num s) = 1 by rewrite E0 -Ty Y T.fit_uint_low size_low.
 have W1:size (Store.acc 3643%num s) = 1 by rewrite (path_value snap _ _ _ _ p3643) T.fit_uint_low size_low.
 have W2:size (Store.acc 3642%num s) = 1 by rewrite (path_value snap _ _ _ _ p3642) T.fit_uint_low size_low.
 have [u U]:=bit _ W. have [a A]:=bit _ W1. have [b B]:=bit _ W2.
 have Facts:V.frontier_facts te s (seed u a b).
 { constructor;first exact (conj Y U).
   constructor;first exact (conj (wire snap _ _ t3643) A).
   constructor;first exact (conj (wire snap _ _ t3642) B).
   constructor;first by split;[exact (wire snap _ _ t1055)|rewrite (path_value snap _ _ _ _ p1055) A single].
   constructor;first by split;[exact (wire snap _ _ t1053)|rewrite (path_value snap _ _ _ _ p1053) B single].
   constructor. }
 have /andP[L D]:=result u a b.
 have Eq:=equations snap _ checked.
 have Fin:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq L.
 have Page:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq D.
 have R1741:good te s 1741%num 1 (Store.acc 1741%num s).
 { split;first exact (wire snap _ _ t1741). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p1741) T.fit_uint_low size_low. }
 have [_ [E1049 _]]:=alias snap 1049%num 1741%num _ _ m1049 R1741.
 rewrite (path_value snap _ _ _ _ p76059local) E1049 (path_value snap _ _ _ _ p1741) Page !single in No.
 rewrite (path_value snap _ _ _ _ p3643) in A. rewrite (path_value snap _ _ _ _ p3642) in B.
 rewrite (path_value snap _ _ _ _ CSRPortIdleControl.CSRPortIdleControl.store) A
   (path_value snap _ _ _ _ CSRPortIdleControl.CSRPortIdleControl.load) B.
 destruct a,b;try discriminate. split;reflexivity.
Qed.
End Run.
Print Assumptions silent.
End CSRPortIFUFaultPage.
