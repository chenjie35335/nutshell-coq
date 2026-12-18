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
From NutFixed Require Import RFPortJointExitMux.
Module RFJointExitWidth.
Import RFJointExitMux.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish RFJointTokenInput RFJointExitCone.
Lemma m3656:check_node dictionary lo_module_0_stmt_99218.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Theorem restore {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let s:=C.current_values state in
 C.fit (Fuint 1) (Store.acc 3656%num s)=[::true] -> Store.acc 3656%num s=[::true].
Proof.
 move=> s.
 have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3656)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in H.
 rewrite (wire snap _ _ t106) (wire snap _ _ t3714) in H.
 have W:size (Store.acc 3656%num s)= 1 by rewrite H T.fit_uint_low size_low.
 by rewrite (T.fit_at_width 1 _ W).
Qed.
Print Assumptions restore.
End RFJointExitWidth.
