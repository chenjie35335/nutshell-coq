From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes.
Import ReferenceTypes.
From NutUpdated Require Import RFPortCSRLogic.
From NutProof Require ValueFlowCertificates.
From NutProof Require Import ValueFlowTypedTargets.
From NutUpdated Require Import DUTAdd64Cone.
From NutUpdated Require Import RFPortForwardTypes RFPortForwardSelect RFPortForwardBank RFPortForwardMux RFPortForwardRead RFPortCSRPrefix.
Module RFForwardOperands.
Module B:=RFForwardBank.
Module D:=RFForwardRead.
Definition ex_flag (right:bool):=if right then 81209%num else 81210%num.
Definition wb_flag (right:bool):=if right then 81333%num else 81384%num.
Definition operand (right:bool):=if right then 8925%num else 8926%num.
Definition source_kind (right:bool):=if right then 8502%num else 8503%num.
Definition ex right s:= ~~is_zero (Store.acc (ex_flag right) s).
Definition wb right s:= ~~is_zero (Store.acc (wb_flag right) s).
Definition forwarded right s :=
 if ex right s then low 64 (Store.acc 8417%num s)
 else if wb right s then low 64 (Store.acc 8425%num s)
 else D.bank_value right s.
Lemma bank_fit right s : low 64 (D.bank_value right s)=D.bank_value right s.
Proof.
 unfold D.bank_value. case: (_ == _);last exact (CSRPrefix.trim _).
 by rewrite -{1}(size_zeros 64) low_size.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma raw right : Store.acc (source_kind right) s=[::false] ->
 exists x y:bool, Store.acc (ex_flag right) s=[::x] /\ Store.acc (wb_flag right) s=[::y] /\
 Store.acc (operand right) s=low 64 (if x then Store.acc 8417%num s
   else if y then Store.acc 8425%num s else Store.acc (D.gated_output right) s).
Proof. destruct right;[exact (RFForwardMux.right_source snap)|exact (RFForwardMux.left_source snap)]. Qed.
Theorem actual right : Store.acc (source_kind right) s=[::false] ->
 Store.acc (operand right) s=forwarded right s.
Proof.
 move=> K. have [x [y [X [Y Z]]]]:=raw right K.
 rewrite Z (D.actual snap right) /forwarded /ex /wb X Y.
 by destruct x,y;rewrite ?bank_fit.
Qed.
End Actual.
Print Assumptions actual.
End RFForwardOperands.
