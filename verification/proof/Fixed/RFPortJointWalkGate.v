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
From NutFixed Require Import RFPortJointTokenRelease RFPortJointTokenInput RFPortJointTokenTypes
 RFPortJointClockEX RFPortJointWalkBranch RFPortJointWalkFlagCone.
Module RFJointWalkGate.
Import RFJointTokenRelease.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish.
Lemma m5222:check_node dictionary lo_module_0_stmt_97675.
Proof. vm_compute;reflexivity. Qed.
Lemma m5089:check_node dictionary lo_module_0_stmt_97847.
Proof. vm_compute;reflexivity. Qed.
Lemma m3730:check_node dictionary lo_module_0_stmt_99182.
Proof. vm_compute;reflexivity. Qed.
Lemma m3729:check_node dictionary lo_module_0_stmt_99183.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma empty : Store.acc 4326%num s=[::false] -> Store.acc 3729%num s=[::false].
Proof.
 move=> Block.
 have Q:Store.acc 3713%num s=[::false] by rewrite (path_value snap _ _ _ _ RFJointTokenInput.p3713) Block.
 have U:=wire snap _ _ RFJointTokenInput.t3713.
 have W:=wire snap _ _ RFJointTokenInput.t106.
 have [T0 E0]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3730)) Logic.eq_refl.
 have [_ E1]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3729)) Logic.eq_refl.
 have Y:=RFJointTokenTypes.typed snap 3626%num (Fuint 1) (or_introl Logic.eq_refl).
 rewrite LoExpressionFacts.value_binary !T.value_ref in E0.
 rewrite LoExpressionFacts.value_binary !T.value_ref in E1.
 cbn [LoFirrtl.type_of_fexpr] in E0, E1, T0.
 rewrite W U in E0 T0.
 rewrite T0 Y in E1.
 rewrite E1 E0 Q RFJointWalkBranch.zero_right. exact (RFJointClockEX.off _).
Qed.
Lemma duplicate:Store.acc 5089%num s=Store.acc 5222%num s.
Proof.
 have [_ E0]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5222)) Logic.eq_refl.
 have [_ E1]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5089)) Logic.eq_refl.
 by rewrite E1 E0.
Qed.
Theorem outputs (a:bool): Store.acc 3542%num s=[::a] ->
 exists r v f:bool,
 Store.acc 5222%num s=[::r && v] /\ Store.acc 3700%num s=[::v] /\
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
 have [_ E0]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5222)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in E0. cbn [LoFirrtl.type_of_fexpr] in E0.
 rewrite (wire snap _ _ t3616) (wire snap _ _ t3700) B3616 B3700 in E0.
 exists r,v,(l || t). split;first by rewrite E0;destruct r,v.
 split;first exact B3700.
 split;first by rewrite (path_value snap _ _ _ _ p3731) Fire single.
 split;last exact Mark.
 by rewrite (path_value snap _ _ _ _ p80154) E1019 (path_value snap _ _ _ _ p1768) Done !single.
Qed.
End Run.
Print Assumptions outputs.
End RFJointWalkGate.
