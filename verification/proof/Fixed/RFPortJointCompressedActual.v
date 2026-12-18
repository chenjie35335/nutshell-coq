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
From NutFixed Require Import RFPortJointLoadBytes RFPortJointImmValue RFPortJointLoadImmediate
 RFPortLoadHistoryIssue RFPortLoadHistoryOffset.
From NutFixed Require Import RFPortJointCompressedBytes RFPortJointCompressedLiteral RFPortJointLiteral.
Module RFJointCompressedActual.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Theorem immediate choices inputs start xs states u w x sent past e sp:
 let op:=RFJointCompressedBytes.key sp in
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::sent::past) ->
 RFJointActive.valid u -> RFJointTicket.rd u (RFJointDestinationISA.format u)<>0 ->
 selected e u=Some (ReferenceLoads.output op) ->
 is_zero (Store.acc 8924%num sent)=true ->
 low 3 (Store.acc 7570%num sent)=low 3 (Store.acc 52564%num u).
Proof.
 move=> op Init Log Live NZ Sel Held.
 have [issue [f [pkt [n [src [Origin Eq]]]]]]:=RFJointWBSource.origin _ _ _ _ _ _ _ _ _ Init Log Live NZ.
 have [Issued [Push [Pos _]]]:=Origin.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt u x.
 have Pattern:=RFJointLoadPattern.selected_word (RFStorage.snapshot uv) e op _ Sel Eq.
 have Fields:=RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Pos _ _ Old CSRPortQueueRead.CSRPortQueueRead.Immediate.
 have I:=RFJointCompressedBytes.packet snap sp Pattern.
 have Y:size (Store.acc 19145%num (lane_store uv))=32 by rewrite Eq size_low.
 have V:=RFJointLiteral.actual (RFStorage.snapshot uv) (RFJointCompressedLiteral.code sp) 52564%num Y
    (RFJointCompressedBytes.literal (RFStorage.snapshot uv) e sp Sel).
 have Pulse:RFCSRIssue.issued past=Some issue by move:Issued;cbn [RFCSRIssue.issued];rewrite Held.
 have [_ [_ Low]]:=RFLoadIssue.joint _ _ _ _ _ _ _ Old Pulse.
 unfold CSRPortQueueRead.CSRPortQueueRead.output in Fields.
 by rewrite Low Fields I V Eq.
Qed.
Print Assumptions immediate.
End RFJointCompressedActual.
