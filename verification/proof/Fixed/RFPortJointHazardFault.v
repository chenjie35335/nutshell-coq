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
Module RFJointHazardFault.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits.
Lemma pf:chain S.table S.base CheckerWiring.regs 1 76496%num 80464%num [::18538;18224].
Proof. vm_compute;reflexivity. Qed.
Lemma lm:chain S.table S.base CheckerWiring.regs 1 76025%num 76024%num [::23554].
Proof. vm_compute;reflexivity. Qed.
Lemma sm:chain S.table S.base CheckerWiring.regs 1 76022%num 76021%num [::23556].
Proof. vm_compute;reflexivity. Qed.

Lemma p80154:chain S.table S.base regs 1 80154%num 1019%num [::18566;23528;94124;102473].
Proof. vm_compute;reflexivity. Qed.
Lemma t80154:check_wire S.table S.base 80154%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p80158:chain S.table S.base regs 1 80158%num 1049%num [::18563;23524;94118;102458].
Proof. vm_compute;reflexivity. Qed.
Lemma t80158:check_wire S.table S.base 80158%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p1741:chain S.table S.base regs 1 1741%num 3639%num [::99301].
Proof. vm_compute;reflexivity. Qed.
Lemma t1741:check_wire S.table S.base 1741%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p1768:chain S.table S.base regs 1 1768%num 3625%num [::99315].
Proof. vm_compute;reflexivity. Qed.
Lemma t1768:check_wire S.table S.base 1768%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p1055:chain S.table S.base regs 1 1055%num 3643%num [::99297].
Proof. vm_compute;reflexivity. Qed.
Lemma t1055:check_wire S.table S.base 1055%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p1053:chain S.table S.base regs 1 1053%num 3642%num [::99298].
Proof. vm_compute;reflexivity. Qed.
Lemma t1053:check_wire S.table S.base 1053%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p3643:chain S.table S.base regs 1 3643%num 4302%num [::98512].
Proof. vm_compute;reflexivity. Qed.
Lemma t3643:check_wire S.table S.base 3643%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p3642:chain S.table S.base regs 1 3642%num 4300%num [::98513].
Proof. vm_compute;reflexivity. Qed.
Lemma t3642:check_wire S.table S.base 3642%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma m1019:check_node dictionary lo_module_0_stmt_101697.
Proof. vm_compute;reflexivity. Qed.
Lemma m1049:check_node dictionary lo_module_0_stmt_101724.
Proof. vm_compute;reflexivity. Qed.
Lemma m80464:check_node dictionary lo_module_0_stmt_17940.
Proof. vm_compute;reflexivity. Qed.
Lemma m3698:check_node dictionary lo_module_0_stmt_99233.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_99234;lo_module_0_stmt_99235;lo_module_0_stmt_99236].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (u a b:bool):=[::(3698%num,(Fuint 1,[::u]));(3643%num,(Fuint 1,[::a]));
 (3642%num,(Fuint 1,[::b]));(1055%num,(Fuint 1,[::a]));(1053%num,(Fuint 1,[::b]))].
Lemma result u a b:
 let t:=V.run_value_flow (seed u a b) nodes in
 V.check_value_target 3625%num [::u || (a || b)] t && V.check_value_target 3639%num [::a || b] t.
Proof. destruct u,a,b;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma single (b:bool): C.fit (Fuint 1) [::b]=[::b].
Proof. by destruct b. Qed.
Theorem finish : CSRPortData.CSRPortData.active s 75994%num=true ->
 CSRPortData.CSRPortData.active s 77895%num=false ->
 is_zero (Store.acc 76496%num s)=true /\ is_zero (Store.acc 76024%num s)=true /\ is_zero (Store.acc 76021%num s)=true.
Proof.
 move=> Valid Off.
 have [X [Y0 [Sm Lm]]]:=RFJointHazardSilent.normal snap Valid Off.
 rewrite (path_value snap _ _ _ _ CSRPortIdleControl.CSRPortIdleControl.load) in X.
 rewrite (path_value snap _ _ _ _ CSRPortIdleControl.CSRPortIdleControl.store) in Y0.
 rewrite (path_value snap _ _ _ _ sm) (path_value snap _ _ _ _ RFJointWBEnable.p76021) T.fit_idempotent in Sm.
 rewrite (path_value snap _ _ _ _ lm) (path_value snap _ _ _ _ RFJointWBEnable.p76024) T.fit_idempotent in Lm.
 rewrite (path_value snap _ _ _ _ RFJointWBEnable.p76021) (path_value snap _ _ _ _ RFJointWBEnable.p76024) Sm Lm.
 split;last by split.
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
 have R1768:good te s 1768%num 1 (Store.acc 1768%num s).
 { split;first exact (wire snap _ _ t1768). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p1768) T.fit_uint_low size_low. }
 have [_ [E1019 _]]:=alias snap 1019%num 1768%num _ _ m1019 R1768.
 have R1741:good te s 1741%num 1 (Store.acc 1741%num s).
 { split;first exact (wire snap _ _ t1741). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p1741) T.fit_uint_low size_low. }
 have [_ [E1049 _]]:=alias snap 1049%num 1741%num _ _ m1049 R1741.
 have R80158:good te s 80158%num 1 (Store.acc 80158%num s).
 { split;first exact (wire snap _ _ t80158). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p80158) T.fit_uint_low size_low. }
 have [_ [E80464 _]]:=alias snap 80464%num 80158%num _ _ m80464 R80158.
 rewrite (path_value snap _ _ _ _ p3643) Y0 in A. injection A as A0.
 rewrite (path_value snap _ _ _ _ p3642) X in B. injection B as B0.
 by rewrite (path_value snap _ _ _ _ pf) E80464 (path_value snap _ _ _ _ p80158) E1049 (path_value snap _ _ _ _ p1741) Page -A0 -B0.
Qed.
End Run.
Print Assumptions finish.
End RFJointHazardFault.
