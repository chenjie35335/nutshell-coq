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
From NutFixed Require Import RFPortJointWindow RFPortJointBusyHistory RFPortJointBusyOrigin RFPortJointBus
 LSUResponseHistory RFPortJointBusyStep.
Module RFJointBusyPair.
Import RFJointBusyOrigin LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Clean:RFJointBusyHistory.no_abort choices inputs start.
Definition locked d p:=Store.acc 8924%num p=[::false] /\ RFJointBusyStep.preserved p d.
Lemma adjacent xs rest states d p past:
 samples inputs=xs++rest -> logged choices start xs states (d::p::past) ->
 pending d -> locked d p.
Proof.
 move=> Split Log Wait.
 have [q [prev [j [w [Mid [D [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [r [older [i [v [Old [P0 [Eq0 Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 subst d p. have Seq:samples inputs=r++i::j::rest by rewrite Split Eq Eq0 -!cats1 -!catA.
 exact (RFJointBusyHistory.held choices inputs start Init Along Clean r (j::rest)
    older i prev v _ _ _ w Seq (RFJointBus.execution _ _ _ _ _ Old) Eval Wait).
Qed.
Theorem pair xs rest states d p q past:
 samples inputs=xs++rest -> logged choices start xs states (d::p::q::past) ->
 Store.acc 80458%num d=[::true;true] -> locked d p /\ locked p q.
Proof.
 move=> Split Log Part.
 have Wait:pending d by unfold pending;rewrite Part.
 split;first exact (adjacent _ _ _ _ _ _ Split Log Wait).
 have [r [prev [i [v [Mid [D [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [s0 [older [j [w [Old [P0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 subst d p.
 have [prefix [input [prior [t [_ [_ [_ [State _]]]]]]]]:=
   LSUResponseHistory.LSUResponseHistory.narrow choices _ start r _ _ _ _ v
     Init (RFJointBus.execution _ _ _ _ _ Mid) Part.
 have Root:=view_root t. rewrite (view_root w) in Root.
 have Busy:pending (lane_store w).
 { unfold pending,lane_store. unfold lane_store in State. rewrite (Some_inj Root).
   by rewrite State. }
 have Full:samples inputs=r++i::rest by rewrite Split Eq -cats1 -catA.
 exact (adjacent _ _ _ _ _ _ Full Mid Busy).
Qed.
End Run.
Print Assumptions pair.
End RFJointBusyPair.
