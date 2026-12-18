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
From NutFixed Require Import RFPortJointWalkGate RFPortJointExitState.
Module RFJointWalkAbsent.
Import RFJointWalkGate.
Import RFJointTokenRelease.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma empty : Store.acc 80196%num s=[::false] -> Store.acc 3729%num s=[::false].
Proof.
 move=> Block.
 have Q:Store.acc 106%num s=[::false] by rewrite (path_value snap _ _ _ _ RFJointTokenInput.p106) Block.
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
 rewrite E1 E0 Q RFJointClockEX.off. exact (RFJointClockEX.off _).
Qed.
End Run.
Lemma tag s:RFJointExitState.coherent s -> Store.acc 3542%num s=[::true] ->
 Store.acc 80458%num s=[::false;true].
Proof.
 move=> [b [m [_ [M [_ [_ H]]]]]] T.
 rewrite M in T. injection T as X. exact (proj2 (H X)).
Qed.
Print Assumptions empty.
End RFJointWalkAbsent.
