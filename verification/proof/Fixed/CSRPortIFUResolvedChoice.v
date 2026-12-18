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
From NutFixed Require Import RFPortJointHazardRedirectTypes RFPortJointHazardRedirectOR RFPortJointHazardRedirectMux CSRPortData.
From NutFixed Require Import CSRPortIFURedirectCause.
From NutFixed Require Import CSRPortPCRedirect CSRPortPCResolved CSRPortIFUResolvedVector CSRPortIFUResolvedFlags.
Module CSRPortIFUResolvedChoice.
Import CSRPortIFURedirectCause.CSRPortIFURedirectCause CheckerRows.CheckerRows.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Definition issue (s:Store.t):=
 if lsb (Store.acc 76463%num s) then C.fit (Fuint 39) (Store.acc 76528%num s)
 else if cause s then C.fit (Fuint 39) (Store.acc 76943%num s)
 else if lsb (Store.acc 76460%num s) then C.fit (Fuint 39) (Store.acc 80782%num s)
 else Store.acc 8406%num s.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let s:=C.current_values state in
 CSRPortPCRedirect.CSRPortPCRedirect.execute s=CSRPortPCResolved.CSRPortPCResolved.pc (issue s).
Proof.
 move=> s.
 have [CSR Valid]:=CSRPortIFUResolvedFlags.CSRPortIFUResolvedFlags.select snap.
 have Wf:size (Store.acc 76463%num s)= 1 by rewrite /s (path_value snap _ _ _ _ p76463) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have [f Af]:=RFJointClockPins.bit _ Wf.
 unfold s in Af |- *. rewrite /CSRPortPCRedirect.CSRPortPCRedirect.execute /issue Valid
  (CSRPortIFUResolvedVector.CSRPortIFUResolvedVector.target snap) CSR Af.
 destruct f;case:(cause (C.current_values state));case:(lsb (Store.acc 76460%num (C.current_values state)));
   try reflexivity;rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent; reflexivity.
Qed.
Print Assumptions actual.
End CSRPortIFUResolvedChoice.
