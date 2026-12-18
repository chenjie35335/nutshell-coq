From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import RFPortJointNoATrace RFPortJointNoAGates.
Module RFJointNoA.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
Theorem actual choices inputs start xs rest previous sample states
 (v:edge_view choices (F.Cycle (size xs)) previous sample states) :
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 samples inputs = cat xs rest -> ProtocolRun.execute choices start xs previous ->
 Store.acc 80183%num (lane_store v)=[::false] /\
 Store.acc 80204%num (lane_store v)=[::false] /\
 Store.acc 80211%num (lane_store v)=[::false].
Proof.
 move=> Init Along Split Trace.
 exact (RFJointNoAGates.quiet_ports (PCPortRegisters.PCPortRegisters.snap v)
  (RFJointNoATrace.source choices inputs start xs rest previous _ sample states v Init Along Split Trace)).
Qed.
Print Assumptions actual.
End RFJointNoA.
