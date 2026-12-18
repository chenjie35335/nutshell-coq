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
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenTypes RFPortJointTokenCapture.
Module RFJointTokenInput.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish.
Lemma p106:chain S.table S.base regs 1 106%num 80196%num [::102826;93894;23192;18530].
Proof. vm_compute;reflexivity. Qed.
Lemma t106:check_wire S.table S.base 106%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p80162:chain S.table S.base regs 1 80162%num 3657%num [::18559;23520;94107;102448;99279].
Proof. vm_compute;reflexivity. Qed.
Lemma t80162:check_wire S.table S.base 80162%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p80157:chain S.table S.base regs 1 80157%num 1021%num [::18564;23527;94123;102472].
Proof. vm_compute;reflexivity. Qed.
Lemma t80157:check_wire S.table S.base 80157%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p1766:chain S.table S.base regs 1 1766%num 3626%num [::99314].
Proof. vm_compute;reflexivity. Qed.
Lemma t1766:check_wire S.table S.base 1766%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p3713:chain S.table S.base regs 1 3713%num 4326%num [::98494].
Proof. vm_compute;reflexivity. Qed.
Lemma t3713:check_wire S.table S.base 3713%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p92:chain S.table S.base regs 1 92%num 91%num [::102833].
Proof. vm_compute;reflexivity. Qed.
Lemma t92:check_wire S.table S.base 92%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma m1021:check_node dictionary lo_module_0_stmt_101699.
Proof. vm_compute;reflexivity. Qed.
Lemma m3626:check_node dictionary lo_module_0_stmt_99179.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma relabel (x y z e r v:bool):
 [::e]=[::x] -> [::if e then r else z]=[::y] -> v && r && e = v && y && x.
Proof. by destruct e;intros A B;injection A as A;injection B as B;subst;rewrite ?andbF. Qed.
Lemma fresh (enable ready valid:bool):
 Store.acc 80157%num s=[::enable] -> Store.acc 80162%num s=[::ready] ->
 Store.acc 80196%num s=[::valid] -> Store.acc 3729%num s=[::valid && ready && enable].
Proof.
 move=> En Ready Valid.
 have Y:=RFJointTokenTypes.typed snap 3626%num (Fuint 1) (or_introl Logic.eq_refl).
 have [Ty [word [_ E0]]]:=S.nodes snap _ _ (find_member _ m3626).
 have W:size (Store.acc 3626%num s) = 1 by rewrite E0 -Ty Y T.fit_uint_low size_low.
 have W1:size (Store.acc 3713%num s) = 1 by rewrite (path_value snap _ _ _ _ p3713) T.fit_uint_low size_low.
 have W2:size (Store.acc 92%num s) = 1 by rewrite (path_value snap _ _ _ _ p92) T.fit_uint_low size_low.
 have [e E]:=bit _ W. have [r R]:=bit _ W1. have [z Z]:=bit _ W2.
 have Facts:V.frontier_facts te s (RFJointTokenCapture.seed valid r z e).
 { constructor;first by split;[exact (wire snap _ _ t106)|rewrite (path_value snap _ _ _ _ p106) Valid single].
   constructor;first exact (conj (wire snap _ _ t3713) R).
   constructor;first exact (conj (wire snap _ _ t92) Z).
   constructor;first exact (conj Y E). constructor. }
 have [Push Mux]:=RFJointTokenCapture.values snap _ _ _ _ Facts.
 have R1766:good te s 1766%num 1 (Store.acc 1766%num s).
 { split;first exact (wire snap _ _ t1766). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p1766) T.fit_uint_low size_low. }
 have [_ [E1021 _]]:=alias snap 1021%num 1766%num _ _ m1021 R1766.
 rewrite (path_value snap _ _ _ _ p80157) E1021 (path_value snap _ _ _ _ p1766) E !single in En.
 rewrite (path_value snap _ _ _ _ p80162) Mux single in Ready.
 by rewrite Push (relabel enable ready z e r valid En Ready).
Qed.
End Run.
Print Assumptions fresh.
End RFJointTokenInput.
