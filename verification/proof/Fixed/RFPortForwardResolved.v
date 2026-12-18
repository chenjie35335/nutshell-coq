From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
Module RFForwardResolved.

Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
(* One ledger for either source port. The newest stored sample is the
   destination WB, so RFJoint.before excludes this instruction's own write. *)
Theorem bank choices init start samples final w x stalls issue tail right :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start samples final ->
 logged choices start samples final (w::x::stalls++issue::tail) ->
 RFCSRIssue.issued (stalls++issue::tail)=Some issue ->
 Store.acc (RFForwardOperands.source_kind right) issue=[::false] ->
 RFForwardHazard.running w ->
 RFForwardHazard.eligible right issue (x::stalls) ->
 let i:=RFForwardHazard.number right issue in
 Store.acc (RFForwardIssue.held right) x=
 if i==0 then zeros 64 else RFJoint.before i (w::x::stalls++issue::tail).
Proof.
 move=> Init Trace Log Issued Kind Live Grant i.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have Scan:=RFForwardLedger.recorded _ _ _ _ _ _ Hist Log.
 have [ys [prior Prefix]]:=RFProduct.suffix _ _ _ _ _ Log [::w] (x::stalls++issue::tail) Logic.eq_refl.
 have Control:=RFForwardHazard.resolve _ _ _ _ (x::stalls) issue tail right Prefix Grant.
 have Path:=RFForwardIssue.actual _ _ _ _ _ _ _ right Prefix Issued Kind.
 have Data:=RFForwardSchedule.read _ _ _ _ (x::stalls) issue tail right Prefix (proj2 Scan) Control.
 unfold RFForwardHazard.running in Live. rewrite Path Data.
 cbn [RFJoint.before]. by rewrite /RFLocalStep.prior Live.
Qed.
Print Assumptions bank.
End RFForwardResolved.
