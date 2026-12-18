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
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointTicket RFPortJointWindow.
From NutFixed Require Import RFPortJointDispatch RFPortJointDestination RFPortJointSignatureOne RFPortJointSignatureWinner.
From NutFixed Require Import RFPortJointWBResolution RFPortJointSignaturePort RFPortJointDestinationISA.
From NutFixed Require Import CSRPortHistoryExtras RFPortJointWBChoice RFPortJointPCOrigin RFPortJointWBSource
 RFPortJointWBDispatch CSRPortDecoderFault RFPortCSRHistory.
From NutFixed Require Import RFPortJointKindInverse.
From NutFixed Require Import RFPortJointGuardLink RFPortJointNoWriter RFPortJointDestinationCode
 RFPortJointSignature RFPortJointWBEncoding RFPortJointWBWidth RFPortJointDiscard RFPortJointZeroFormat.
From NutFixed Require Import RFPortJointNoDestination RFPortJointGateForward RFPortJointGuardedWriter.
From NutFixed Require Import RFPortJointReportRows RFPortJointReportStep RFPortJointGateReject RFPortJointKindBudget RFPortJointCompactZero.
From NutFixed Require Import RFPortJointStackGate RFPortJointReportClass RFPortJointKindClass.
From NutFixed Require Import RFPortJointHintMask CSRPortDecoderTable ForwardNodes.
From NutFixed Require Import RFPortJointCLinkGate RFPortJointWBSkip RFPortJointSignatureMask.
From NutFixed Require Import RFPortJointCLink RFPortJointMoveGate RFPortJointAlternate.
From NutFixed Require Import RFPortJointReservedFields RFPortJointReservedPacket RFPortJointReservedEffect RFPortJointReservedPatterns RFPortJointReservedWrites RFPortJointReservedRows.
Module RFJointReservedClass.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointSignatureOne RFJointTicket RFJointReservedEffect.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary lanes R.eval_module writes.
Theorem resolve choices inputs start xs states rest u w x past issue f pkt n src r:
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 samples inputs=xs++rest -> logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u -> writer u=None -> is_zero (Store.acc 75730%num u)=false ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 RFJointKindInverse.matched (Store.acc 83858%num pkt) r -> covers r ->
 RFJointAlternate.handled x past.
Proof.
 move=> Init Along Full Log Live No Fetch Packet M Shape.
 have Eq:=RFJointGuardLink.matching _ _ _ _ _ _ _ _ _ _ _ _ _ Log Live Fetch Packet.
 have [p2 [s1 [c [uv [Tail [U [Eq2 C2]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [b [wv [Mid [W [Eq1 C1]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [p [prev [a [v [Old [X [Eq0 C0]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 have Seq:samples inputs=p++a::b::c::rest by rewrite Full Eq2 Eq1 Eq0 -!cats1 -!catA.
 have Hit:=proj1 (proj2 Packet).
 have Safe:=RFJointReservedPacket.issued _ _ _ Init Along _ _ _ _ Hit _ _ _ Old Seq.
 subst u. have Snap:=RFStorage.snapshot uv.
 move/orP:Shape=>[/andP[L H]|/andP[L H]].
 - have A:=field _ _ 1 0 _ Logic.eq_refl M L.
   have B:=field _ _ 15 13 _ Logic.eq_refl M H.
   exfalso. apply (RFJointReservedWrites.stack_write Snap Live No).
   + rewrite Eq. exact (RFJointReservedPatterns.stack_ok _ A B).
   rewrite Eq (RFJointWBEncoding.field _ 12 5 Logic.eq_refl).
   move=> Zero. exact (Safe (RFJointReservedFields.stack _ A B Zero)).
 have A:=field _ _ 1 0 _ Logic.eq_refl M L.
 have B:=field _ _ 15 13 _ Logic.eq_refl M H.
 have NZ:extract 6 2 (Store.acc 19145%num (lane_store uv)) ++
         extract 12 12 (Store.acc 19145%num (lane_store uv))<>zeros 6.
 { rewrite Eq (RFJointWBEncoding.field _ 6 2 Logic.eq_refl) (RFJointWBEncoding.field _ 12 12 Logic.eq_refl).
   move=> Zero. exact (Safe (RFJointReservedFields.upper _ A B Zero)). }
 case S:(extract 11 7 (Store.acc 19145%num (lane_store uv))==from_nat 5 2).
 - exfalso. apply (RFJointReservedWrites.sp_write Snap No);last exact NZ.
   have Sp:=eqP S. rewrite Eq (RFJointWBEncoding.field _ 11 7 Logic.eq_refl) in Sp.
   rewrite Eq. exact (RFJointReservedPatterns.sp_ok _ A B Sp).
 have Pat:=RFJointReservedPatterns.upper_ok _ A B. rewrite -Eq in Pat.
 have Zero:=RFJointReservedWrites.upper_write Snap Live No Pat NZ (elimF eqP S).
 rewrite Eq (RFJointWBEncoding.field _ 11 7 Logic.eq_refl) in Zero.
 left. right. exists issue,f,pkt,n,src. split;first exact Packet. split;last exact Zero.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
      (RFCSRInstruction.issued _ _ _ _ Hit) _ _ Old.
 subst pkt. exact (RFJointReservedEffect.selected snap A B Zero).
Qed.
Print Assumptions resolve.
End RFJointReservedClass.
