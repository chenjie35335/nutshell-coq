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
From NutFixed Require Import RFPortJointTokenInput RFPortJointTokenGate.
Module RFJointTokenVM.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish RFJointTokenInput.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem clean : Store.acc 80157%num s=[::true] -> Store.acc 80162%num s=[::true] ->
 Store.acc 80196%num s=[::true] -> Store.acc 80464%num s=[::false] /\
 Store.acc 4301%num s=[::false] /\ Store.acc 4299%num s=[::false].
Proof.
 move=> En Ready Valid.
 have Y:=RFJointTokenTypes.typed snap 3626%num (Fuint 1) (or_introl Logic.eq_refl).
 have [Ty [word [_ E0]]]:=S.nodes snap _ _ (find_member _ m3626).
 have W:size (Store.acc 3626%num s) = 1 by rewrite E0 -Ty Y T.fit_uint_low size_low.
 have W1:size (Store.acc 3713%num s) = 1 by rewrite (path_value snap _ _ _ _ p3713) T.fit_uint_low size_low.
 have W2:size (Store.acc 92%num s) = 1 by rewrite (path_value snap _ _ _ _ p92) T.fit_uint_low size_low.
 have [e E]:=bit _ W. have [r R]:=bit _ W1. have [z Z]:=bit _ W2.
 have Facts:V.frontier_facts te s (RFJointTokenCapture.seed true r z e).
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
 injection En as Xe. subst e. change ([::r]=[::true]) in Ready.
 exact (RFJointTokenGate.clear snap (Logic.eq_trans R Ready)).
Qed.
End Run.
Print Assumptions clean.
End RFJointTokenVM.
