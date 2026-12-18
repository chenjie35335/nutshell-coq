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
From NutFixed Require Import RFPortJointLoadSlot RFPortJointReadRows RFPortJointReadMask
 RFPortJointWBMatch RFPortLoadHistoryPattern RFPortJointGuardLink RFPortJointSignatureOne.
Module RFJointReportActive.
Import RFJointLoadSlot.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Lemma word {choices phase states st te} (snap:S.snapshot choices phase states st te) op b:
 let s:=C.current_values st in
 is_zero (Store.acc (RFJointReadRows.gate op) s)=false ->
 Store.acc 19145%num s=low 32 b -> RFLoadPattern.pattern op b.
Proof.
 move=> s Gate Word. have Match:=RFJointReadMask.from_gate snap op Gate. rewrite Word in Match.
 have [M T]:=RFJointLoadPattern.correspondence op.
 rewrite /RFLoadPattern.pattern M T.
 exact (RFJointWBMatch.lift _ _ _ (RFJointReadMask.width op) (eqP Match)).
Qed.
Theorem unit choices start xs states u w x past issue f pkt n src op:
 logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u -> is_zero (Store.acc 75730%num u)=false ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true pkt ->
 is_zero (Store.acc (RFJointReadRows.gate op) u)=false ->
 Store.acc 8367%num x=from_nat 3 1.
Proof.
 move=> Log Live Fetch Origin OK Gate.
 have Eq:=RFJointGuardLink.matching _ _ _ _ _ _ _ _ _ _ _ _ _ Log Live Fetch Origin.
 have [Issued [Push [Pos _]]]:=Origin.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt u x.
 have Pattern:=word (RFStorage.snapshot uv) op _ Gate Eq.
 have [Unit Func]:=RFJointLoadFU.fields snap true op Pattern OK.
 have Fields:=RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Pos _ _ Old.
 have IE:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Old.
 have A:Store.acc 8367%num (lane_store v)=C.fit (Fuint 3) (Store.acc (CSRPortQueueRead.CSRPortQueueRead.output CSRPortQueueRead.CSRPortQueueRead.FunctionalUnit) issue):=IE CSRPortIssueRegisters.CSRPortIssueRegisters.Unit.
 by rewrite A (Fields CSRPortQueueRead.CSRPortQueueRead.FunctionalUnit) Unit.
Qed.
Print Assumptions unit.
End RFJointReportActive.
