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
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenFire RFPortJointTokenMark.
Module RFJointExitRelease.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish.
Lemma p3731:chain S.table S.base regs 1 3731%num 4316%num [::98516].
Proof. vm_compute;reflexivity. Qed.
Lemma t3731:check_wire S.table S.base 3731%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p3700:chain S.table S.base regs 1 3700%num 4325%num [::98495].
Proof. vm_compute;reflexivity. Qed.
Lemma t3700:check_wire S.table S.base 3700%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p3616:chain S.table S.base regs 1 3616%num 3615%num [::99324].
Proof. vm_compute;reflexivity. Qed.
Lemma t3616:check_wire S.table S.base 3616%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t3542:check_wire S.table S.base 3542%num 1.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem outputs (a:bool): Store.acc 3542%num s=[::a] ->
 exists r v f:bool,
 Store.acc 3616%num s=[::r] /\ Store.acc 3700%num s=[::v] /\
 Store.acc 3731%num s=[::(r && v) || f] /\
 Store.acc 80154%num s=[::(v && ~~a) || f] /\
 Store.acc 3541%num s=[::~~(r && v) && (a || v)].
Proof.
 move=> A.
 have W3616:size (Store.acc 3616%num s) = 1 by rewrite (path_value snap _ _ _ _ p3616) T.fit_uint_low size_low.
 have [r B3616]:=bit _ W3616.
 have W3700:size (Store.acc 3700%num s) = 1 by rewrite (path_value snap _ _ _ _ p3700) T.fit_uint_low size_low.
 have [v B3700]:=bit _ W3700.
 have W3643:size (Store.acc 3643%num s) = 1 by rewrite (path_value snap _ _ _ _ p3643) T.fit_uint_low size_low.
 have [l B3643]:=bit _ W3643.
 have W3642:size (Store.acc 3642%num s) = 1 by rewrite (path_value snap _ _ _ _ p3642) T.fit_uint_low size_low.
 have [t B3642]:=bit _ W3642.
 have F:V.frontier_facts te s (RFJointTokenFire.seed r v a l t).
 { constructor;first exact (conj (wire snap _ _ t3616) B3616).
   constructor;first exact (conj (wire snap _ _ t3700) B3700).
   constructor;first exact (conj (wire snap _ _ t3542) A).
   constructor;first exact (conj (wire snap _ _ t3643) B3643).
   constructor;first exact (conj (wire snap _ _ t3642) B3642). constructor. }
 have M:V.frontier_facts te s (RFJointTokenMark.seed r v a).
 { constructor;first exact (conj (wire snap _ _ t3616) B3616).
   constructor;first exact (conj (wire snap _ _ t3700) B3700).
   constructor;first exact (conj (wire snap _ _ t3542) A). constructor. }
 have [Fire Done]:=RFJointTokenFire.values snap _ _ _ _ _ F.
 have Mark:=RFJointTokenMark.values snap _ _ _ M.
 have R1768:good te s 1768%num 1 (Store.acc 1768%num s).
 { split;first exact (wire snap _ _ t1768). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p1768) T.fit_uint_low size_low. }
 have [_ [E1019 _]]:=alias snap 1019%num 1768%num _ _ m1019 R1768.
 exists r,v,(l || t). split;first exact B3616. split;first exact B3700. split;first by rewrite (path_value snap _ _ _ _ p3731) Fire single.
 split;last exact Mark.
 by rewrite (path_value snap _ _ _ _ p80154) E1019 (path_value snap _ _ _ _ p1768) Done !single.
Qed.
End Run.
Print Assumptions outputs.
End RFJointExitRelease.
