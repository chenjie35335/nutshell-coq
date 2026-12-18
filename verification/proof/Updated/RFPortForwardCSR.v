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
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutUpdated Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutUpdated Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutUpdated Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutUpdated Require Import RFPortLoadBindings RFPortLoadRoute RFPortLoadReference RFPortLoadSelect RFPortLoadOffset RFPortLoadPartial RFPortLoadReferenceShift.
From NutUpdated Require Import RFPortForwardBank RFPortForwardOperands RFPortForwardLedger RFPortForwardIssue
 RFPortForwardSchedule RFPortCSRHistory.
From NutUpdated Require CSRPortOperands CSRPortRS1Prior CSRPortRS1Bank.
Module RFForwardCSR.
Import CSRPortRS1Prior.CSRPortRS1Prior CSRPortOperands.CSRPortOperands.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
(* In the CSR three-view window stores begin with reference, WB, EX.
   Resolve the register-source request against the WB ledger immediately
   before that WB edge. The data path itself is never hypothesized. *)
Definition schedule w x stalls issue tail :=
 RFCSRIssue.issued (stalls++issue::tail)=Some issue /\
 Store.acc 8503%num issue=[::false] /\ Store.acc 8499%num issue=CSRPortOperands.CSRPortOperands.index x /\
 is_zero (Store.acc 8544%num w)=true /\
 RFForwardSchedule.control false issue (to_nat (Store.acc 8499%num issue)) (x::stalls).
Theorem derive accept choices init start samples final u w x stalls issue tail :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start samples final ->
 logged choices start samples final (u::w::x::stalls++issue::tail) ->
 earlier accept (u::w::x::stalls++issue::tail) ->
 schedule w x stalls issue tail -> forwarded accept choices start samples final x.
Proof.
 move=> Init Trace Log Earlier [Issued [Kind [Addr [Live Grant]]]].
 exists (u::w::x::stalls++issue::tail). split;first exact Log. split;first exact Earlier.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have Scan:=RFForwardLedger.recorded _ _ _ _ _ _ Hist Log.
 have [ys [prior Prefix]]:=RFProduct.suffix _ _ _ _ _ Log [::u;w] (x::stalls++issue::tail) Logic.eq_refl.
 have Path:=RFForwardIssue.csr _ _ _ _ _ _ _ Prefix Issued Kind.
 have Bank:=RFForwardSchedule.read _ _ _ _ (x::stalls) issue tail false Prefix
  (proj2 (proj2 Scan)) Grant.
 rewrite Path Bank -Addr.
 unfold CSRPortRS1Bank.CSRPortRS1Bank.select,values.
 cbn [behead RFJoint.before RFForwardBank.src RFForwardBank.read_index].
 by rewrite /RFLocalStep.prior Live.
Qed.
Print Assumptions derive.
End RFForwardCSR.
