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
Module RFJointFaultProjection.
Import RFJointHazardFault.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits.
Definition fired (s:Store.t) n:=~~is_zero (C.fit (Fuint 1) (Store.acc n s)).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma load_path:chain S.table S.base CheckerWiring.regs 1 76024%num 80463%num [::18539;18225].
Proof. vm_compute;reflexivity. Qed.
Lemma store_path:chain S.table S.base CheckerWiring.regs 1 76021%num 80462%num [::18540;18226].
Proof. vm_compute;reflexivity. Qed.
Lemma page:
 ~~ is_zero (Store.acc 76496%num s)=(fired s 4302%num || fired s 4300%num).
Proof.
 have Y:=RFJointPageTypes.typed snap 3698%num (Fuint 1) (or_introl Logic.eq_refl).
 have [Ty [word [_ E0]]]:=S.nodes snap _ _ (find_member _ RFJointHazardFault.m3698).
 have W:size (Store.acc 3698%num s) = 1 by rewrite E0 -Ty Y T.fit_uint_low size_low.
 have W1:size (Store.acc 3643%num s) = 1 by rewrite (path_value snap _ _ _ _ RFJointHazardFault.p3643) T.fit_uint_low size_low.
 have W2:size (Store.acc 3642%num s) = 1 by rewrite (path_value snap _ _ _ _ RFJointHazardFault.p3642) T.fit_uint_low size_low.
 have [u U]:=bit _ W. have [a A]:=bit _ W1. have [b B]:=bit _ W2.
 have Facts:V.frontier_facts te s (RFJointHazardFault.seed u a b).
 { constructor;first exact (conj Y U).
   constructor;first exact (conj (wire snap _ _ RFJointHazardFault.t3643) A).
   constructor;first exact (conj (wire snap _ _ RFJointHazardFault.t3642) B).
   constructor;first by split;[exact (wire snap _ _ RFJointHazardFault.t1055)|rewrite (path_value snap _ _ _ _ RFJointHazardFault.p1055) A RFJointHazardFault.single].
   constructor;first by split;[exact (wire snap _ _ RFJointHazardFault.t1053)|rewrite (path_value snap _ _ _ _ RFJointHazardFault.p1053) B RFJointHazardFault.single].
   constructor. }
 have /andP[L D]:=RFJointHazardFault.result u a b.
 have Eq:=ForwardNodes.ForwardNodes.equations snap RFJointHazardFault.nodes RFJointHazardFault.checked.
 have Fin:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq L.
 have Page:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq D.
 have R1768:good te s 1768%num 1 (Store.acc 1768%num s).
 { split;first exact (wire snap _ _ RFJointHazardFault.t1768). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ RFJointHazardFault.p1768) T.fit_uint_low size_low. }
 have [_ [E1019 _]]:=alias snap 1019%num 1768%num _ _ RFJointHazardFault.m1019 R1768.
 have R1741:good te s 1741%num 1 (Store.acc 1741%num s).
 { split;first exact (wire snap _ _ RFJointHazardFault.t1741). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ RFJointHazardFault.p1741) T.fit_uint_low size_low. }
 have [_ [E1049 _]]:=alias snap 1049%num 1741%num _ _ RFJointHazardFault.m1049 R1741.
 have R80158:good te s 80158%num 1 (Store.acc 80158%num s).
 { split;first exact (wire snap _ _ RFJointHazardFault.t80158). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ RFJointHazardFault.p80158) T.fit_uint_low size_low. }
 have [_ [E80464 _]]:=alias snap 80464%num 80158%num _ _ RFJointHazardFault.m80464 R80158.
 rewrite (path_value snap _ _ _ _ RFJointHazardFault.p3643) in A.
 rewrite (path_value snap _ _ _ _ RFJointHazardFault.p3642) in B.
 rewrite (path_value snap _ _ _ _ RFJointHazardFault.pf) E80464 (path_value snap _ _ _ _ RFJointHazardFault.p80158) E1049 (path_value snap _ _ _ _ RFJointHazardFault.p1741) Page.
 by rewrite /fired A B;destruct a,b.
Qed.
Theorem signals:
 (~~ is_zero (Store.acc 76496%num s) || ~~ is_zero (Store.acc 76024%num s) || ~~ is_zero (Store.acc 76021%num s))=
 (fired s 4302%num || fired s 4300%num || fired s 80463%num || fired s 80462%num).
Proof. by rewrite page (path_value snap _ _ _ _ load_path) (path_value snap _ _ _ _ store_path). Qed.
End Run.
Print Assumptions signals.
End RFJointFaultProjection.
