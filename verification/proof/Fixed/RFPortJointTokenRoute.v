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
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenIdle RFPortJointTokenQuietTypes.
Module RFJointTokenRoute.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish.
Lemma t4302:check_wire S.table S.base 4302%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t4300:check_wire S.table S.base 4300%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma m3639:check_node dictionary lo_module_0_stmt_99236.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma quiet:Store.acc 4302%num s=[::false] -> Store.acc 4300%num s=[::false] ->
 Store.acc 80464%num s=[::false].
Proof.
 move=> Z4302 Z4300.
 have [X D]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3639)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in D. cbn [LoFirrtl.type_of_fexpr] in D.
 rewrite (wire snap _ _ t1055) (wire snap _ _ t1053)
  (path_value snap _ _ _ _ p1055) (path_value snap _ _ _ _ p1053)
  (path_value snap _ _ _ _ p3643) (path_value snap _ _ _ _ p3642) Z4302 Z4300 in D.
 have R1741:good te s 1741%num 1 (Store.acc 1741%num s).
 { split;first exact (wire snap _ _ t1741). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p1741) T.fit_uint_low size_low. }
 have [_ [E1049 _]]:=alias snap 1049%num 1741%num _ _ m1049 R1741.
 have R80158:good te s 80158%num 1 (Store.acc 80158%num s).
 { split;first exact (wire snap _ _ t80158). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p80158) T.fit_uint_low size_low. }
 have [_ [E80464 _]]:=alias snap 80464%num 80158%num _ _ m80464 R80158.
 by rewrite E80464 (path_value snap _ _ _ _ p80158) E1049 (path_value snap _ _ _ _ p1741) D.
Qed.
End Run.
Print Assumptions quiet.
End RFJointTokenRoute.
