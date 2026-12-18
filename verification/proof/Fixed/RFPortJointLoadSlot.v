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
Module RFJointLoadSlot.


Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Lemma fit (op:ReferenceLoads.operation):
 C.fit (Fuint 3) (from_nat 3 1)=from_nat 3 1 /\
 C.fit (Fuint 7) (from_nat 7 (ReferenceLoads.tag op))=RFLoadControl.tagbits op.
Proof. split;first reflexivity. exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 7 _ (size_from_nat _ _)). Qed.
Theorem decoded choices inputs start xs states u w x past e op:
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u -> RFJointTicket.rd u (RFJointDestinationISA.format u)<>0 ->
 selected e u=Some (ReferenceLoads.output op) ->
 (forall issue f pkt n src,RFJointPCOrigin.packet past issue f pkt n src ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true pkt) ->
 Store.acc 8367%num x=from_nat 3 1 /\ Store.acc 8366%num x=RFLoadControl.tagbits op.
Proof.
 move=> Init Log Live NZ Sel Normal.
 have [issue [f [pkt [n [src [Origin Eq]]]]]]:=RFJointWBSource.origin _ _ _ _ _ _ _ _ _ Init Log Live NZ.
 have OK:=Normal _ _ _ _ _ Origin.
 have [Issued [Push [Pos _]]]:=Origin.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt u x.
 have Pattern:=RFJointLoadPattern.selected_word (RFStorage.snapshot uv) e op _ Sel Eq.
 have [Unit Func]:=RFJointLoadFU.fields snap true op Pattern OK.
 have Fields:=RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Pos _ _ Old.
 have IE:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Old.
 have A:Store.acc 8367%num (lane_store v)=C.fit (Fuint 3) (Store.acc (CSRPortQueueRead.CSRPortQueueRead.output CSRPortQueueRead.CSRPortQueueRead.FunctionalUnit) issue):=IE CSRPortIssueRegisters.CSRPortIssueRegisters.Unit.
 have B:Store.acc 8366%num (lane_store v)=C.fit (Fuint 7) (Store.acc (CSRPortQueueRead.CSRPortQueueRead.output CSRPortQueueRead.CSRPortQueueRead.Op) issue):=IE CSRPortIssueRegisters.CSRPortIssueRegisters.Func.
 rewrite A B (Fields CSRPortQueueRead.CSRPortQueueRead.FunctionalUnit) (Fields CSRPortQueueRead.CSRPortQueueRead.Op) Unit Func.
 exact (fit op).
Qed.
Print Assumptions decoded.
End RFJointLoadSlot.
