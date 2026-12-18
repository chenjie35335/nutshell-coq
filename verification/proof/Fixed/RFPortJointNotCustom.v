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
From NutFixed Require PCPortQueue RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueStep.
From NutFixed Require Import RFPortJointPCDual PCPortRegisters CSRPortQueuePush.
From NutFixed Require Import RFPortJointPCFetch CSRPortFrontendRoute FrontendPCTransport.
From NutFixed Require Import RFPortJointNoALegal CSRPortFrontendReplay RFPortJointWindow RFPortJointBus.
From NutFixed Require Import RFPortJointPacketCustom RFPortJointKindInverse CSRPortAtomInverse CSRPortDecoderTable CSRPortPriority.
Module RFJointNotCustom.
Import LoRunPrefixSamples.LoRunPrefixSamples CSRPortAtomInverse.CSRPortAtomInverse.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Import CSRPortPriority.CSRPortPriority.
Definition custom r:=(low 7 (padded 64 (mask r)) == ones 7) &&
 (low 7 (padded 64 (tag r)) == from_nat 7 107).
Lemma counted : size (filter (fun r=> RFJointKindInverse.writing r && custom r)
 CSRPortDecoderTable.CSRPortDecoderTable.aKind) = 1.
Proof. vm_compute;reflexivity. Qed.
Lemma excludes pkt r:
 RFJointPacketCustom.admissible pkt ->
 RFJointKindInverse.matched (Store.acc 83858%num pkt) r -> custom r=false.
Proof.
 move=> Legal Match. case P:(custom r);last reflexivity.
 exfalso. apply Legal. move/andP:P=>[/eqP M /eqP T].
 unfold RFJointKindInverse.matched in Match.
 rewrite Match (low_low _ (Logic.eq_refl true : 7<=64)) (keep _ _ _ M) in T.
 exact T.
Qed.
Theorem actual choices inputs start xs states rest u w x past f pkt r:
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 samples inputs=xs++rest -> logged choices start xs states (u::w::x::past) ->
 RFCSRPush.issued f past=Some(pkt,true) ->
 RFJointKindInverse.matched (Store.acc 83858%num pkt) r -> custom r=false.
Proof.
 move=> Init Along Full Log Hit M.
 have [p2 [s1 [c [uv [Tail [U [Eq2 C2]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [b [wv [Mid [W [Eq1 C1]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [p [prev [a [v [Old [X [Eq0 C0]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 have Seq:samples inputs=p++a::b::c::rest by rewrite Full Eq2 Eq1 Eq0 -!cats1 -!catA.
 exact (excludes _ _ (RFJointPacketCustom.issued _ _ _ Init Along _ _ _ _ Hit _ _ _ Old Seq) M).
Qed.
Print Assumptions actual.
Print Assumptions counted.
End RFJointNotCustom.
