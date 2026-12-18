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
From NutUpdated Require Import RFPortStorage RFPortCSRHistory RFPortCSRPush.
From NutUpdated Require PCPortQueue RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueStep.
From NutUpdated Require Import RFPortForwardDecode RFPortCSRInputs RFPortCSRInstruction RFPortLoadHistoryDispatch
 RFPortForwardQueueFields RFPortForwardCSR RFPortForwardSchedule.
From NutUpdated Require CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderFault CSRPortDecoderOverride
 CSRPortOperands CSRPortDecode CSRPortQueueRead CSRPortQueuePush CSRPortRS1Prior.
From NutUpdated Require Import RFPortForwardSource RFPortForwardHazard RFPortForwardIssue RFPortForwardBank
 RFPortForwardLedger RFPortForwardOperands RFPortJoint.
Module RFForwardResolved.
Import CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderFault.CSRPortDecoderFault.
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
Theorem derive accept choices init start samples final u w x stalls issue tail f pkt p op :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start samples final ->
 logged choices start samples final (u::w::x::stalls++issue::tail) ->
 CSRPortRS1Prior.CSRPortRS1Prior.earlier accept (u::w::x::stalls++issue::tail) ->
 RFCSRIssue.issued (stalls++issue::tail)=Some issue ->
 RFCSRPush.issued f (stalls++issue::tail)=Some (pkt,p) ->
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
 pattern op (Store.acc (word p) pkt) -> clear p pkt ->
 is_zero (Store.acc 8544%num w)=true ->
 RFForwardHazard.eligible false issue (x::stalls) ->
 CSRPortOperands.CSRPortOperands.forwarded accept choices start samples final x.
Proof.
 move=> Init Trace Log Earlier Issued Push Pos Code Clear Live Grant.
 have [ys [prior Prefix]]:=RFProduct.suffix _ _ _ _ _ Log [::u;w] (x::stalls++issue::tail) Logic.eq_refl.
 have Grant0:=RFForwardHazard.resolve _ _ _ _ (x::stalls) issue tail false Prefix Grant.
 exact (RFForwardSource.derive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init Trace Log Earlier
    Issued Push Pos Code Clear Live Grant0).
Qed.
Print Assumptions bank.
Print Assumptions derive.
End RFForwardResolved.
