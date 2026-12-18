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
From NutFixed Require Import RFPortStorage RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require PCPortQueue RFPortJointWBQueueRead RFPortJointWBQueuePush RFPortJointWBQueueStep.
From NutFixed Require Import RFPortJointPCOrigin RFPortJointWBResult RFPortJointTicket RFPortJointDestinationISA
 CSRPortThreeView EventPortSignals CSRPortQueueRead CSRPortDecoderPaths.
From NutFixed Require Import RFPortJointLoadFU RFPortJointLoadPattern RFPortJointWBSource RFPortLoadReference
 CSRPortIssueRegisters CSRPortDecoderFault RFPortLoadHistoryControl RFPortJointActive.
From NutFixed Require Import RFPortJointLoadBytes
 RFPortLoadHistoryIssue RFPortLoadHistoryOffset.
From NutFixed Require Import RFPortJointGrant RFPortJointOperands RFPortJointLoadSrc RFPortJointLoadRS1
 RFPortForwardQueueFields RFPortForwardHazard CSRPortLoggedPacket.
From NutFixed Require RFPortForwardQueueRead.
From NutFixed Require Import RFPortJointSignatureOne RFPortJointPairKind RFPortJointPairRouting.
From NutFixed Require Import RFPortJointPairPrime RFPortJointPairSelectors.
Module RFJointPairOwner.
Import RFPortForwardQueueRead.RFPortForwardQueueRead.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Definition source row u issue:=
 Store.acc 8503%num issue=[::false] /\ Store.acc 8499%num issue=Store.acc (RFJointPairPrime.chosen false (row_data row)) u /\
 Store.acc 8502%num issue=[::false] /\ Store.acc 8498%num issue=Store.acc (RFJointPairPrime.chosen true (row_data row)) u.
Theorem actual choices inputs start xs states u w x past row :
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u -> RFJointTicket.rd u (RFJointDestinationISA.format u)<>0 ->
 RFJointSignatureOne.writer u=Some row -> row_data row \in RFJointPairKind.outputs ->
 (forall issue f pkt n src,RFJointPCOrigin.packet past issue f pkt n src ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true pkt) ->
 exists issue, RFCSRIssue.issued past=Some issue /\ source row u issue.
Proof.
 move=> Init Log Live NZ Writer Reg Normal.
 have [issue [f [pkt [n [src [Origin Eq]]]]]]:=RFJointWBSource.origin _ _ _ _ _ _ _ _ _ Init Log Live NZ.
 have OK:=Normal _ _ _ _ _ Origin.
 have [Issued [Push [Pos _]]]:=Origin.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt u x.
 have [K [I [L J]]]:=RFJointPairRouting.actual (RFStorage.snapshot uv) snap row Live NZ Writer Reg Eq OK.
 have FF:=RFForwardFields.fields choices start _ _ _ _ _ Issued Push Pos _ _ Old.
 have DD:=RFLoadDispatch.fields choices start _ _ _ _ _ Issued Push Pos _ _ Old.
 exists issue. split;first exact Issued.
 split;first exact (Logic.eq_trans (FF Kind1) K).
 split;first exact (Logic.eq_trans (FF Src1) I).
 split;first exact (Logic.eq_trans (DD CSRPortQueueRead.CSRPortQueueRead.SrcKind) L).
 exact (Logic.eq_trans (DD CSRPortQueueRead.CSRPortQueueRead.RfSrc) J).
Qed.
Print Assumptions actual.
End RFJointPairOwner.
