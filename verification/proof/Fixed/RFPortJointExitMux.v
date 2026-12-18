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
From NutFixed Require Import RFPortJointTokenInput RFPortJointExitCone.
Module RFJointExitMux.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish RFJointTokenInput RFJointExitCone.
Lemma t3714:check_wire S.table S.base 3714%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p3714:chain S.table S.base regs 1 3714%num 3554%num [::98585;99342].
Proof. vm_compute;reflexivity. Qed.
Lemma p3715:chain S.table S.base regs 1 3715%num 3588%num [::98584;99348].
Proof. vm_compute;reflexivity. Qed.
Lemma p3589:chain S.table S.base regs 1 3589%num 3588%num [::99348].
Proof. vm_compute;reflexivity. Qed.
Lemma t3715:check_wire S.table S.base 3715%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p3616:chain S.table S.base regs 1 3616%num 3615%num [::99324].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem route (b enable ready valid:bool):
 Store.acc 3554%num s=[::b] ->
 Store.acc 80157%num s=[::enable] -> Store.acc 80162%num s=[::ready] ->
 Store.acc 80196%num s=[::valid] ->
 exists z:bool, Store.acc 92%num s=[::z] /\
 Store.acc 3656%num s=[::if enable then b else valid] /\
 Store.acc 3616%num s=[::~~enable || z] /\
 Store.acc 3589%num s=[::~~enable || z] /\
 Store.acc 3715%num s=[::~~enable || z] /\
 (enable=false -> ready=z).
Proof.
 move=> B En Ready Valid.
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
 have Pin:Store.acc 3714%num s=[::b] by rewrite (path_value snap _ _ _ _ p3714) B single.
 have F:V.frontier_facts te s (cache_seed valid b e).
 { constructor;first by split;[exact (wire snap _ _ t106)|rewrite (path_value snap _ _ _ _ p106) Valid single].
   constructor;first exact (conj (wire snap _ _ t3714) Pin).
   constructor;first exact (conj Y E). constructor. }
 have G:V.frontier_facts te s (bypass_seed z e).
 { constructor;first exact (conj (wire snap _ _ t92) Z).
   constructor;first exact (conj Y E). constructor. }
 have Result:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s F (equations snap _ cache_checked) (cache_result valid b e).
 have Pass:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s G (equations snap _ bypass_checked) (bypass_result z e).
 have Port:Store.acc 3715%num s=[::~~e || z] by rewrite (path_value snap _ _ _ _ p3715) Pass single.
 have Q:V.frontier_facts te s (ready_seed (~~e || z) e).
 { constructor;first exact (conj (wire snap _ _ t3715) Port).
   constructor;first exact (conj Y E). constructor. }
 have Resp:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Q (equations snap _ ready_checked) (ready_result (~~e || z) e).
 injection En as Ex. subst enable.
 exists z. split;first exact Z. split;first exact Result. split.
 - by rewrite (path_value snap _ _ _ _ p3616) Resp single; destruct e.
 split;first by rewrite (path_value snap _ _ _ _ p3589) Pass single.
 split;first exact Port. move=> Eq. rewrite Eq in Ready. by injection Ready.
Qed.
End Run.
Print Assumptions route.
End RFJointExitMux.
