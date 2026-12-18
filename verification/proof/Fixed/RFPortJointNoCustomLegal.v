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
From NutProof Require Import DecoderMaskProjection.
From NutFixed Require Import RFPortJointNoCustomOpcode CSRPortFrontendGate CSRPortFrontendRoute CSRPortFrontendReplay
 CSRPortStandard CSRPortPriority CSRPortQueueDecode CSRPortDecoderPaths DUTFrontendPipelineHistory.
Module RFJointNoCustomLegal.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortFrontendReplay.CSRPortFrontendReplay CSRPortStandard.CSRPortStandard
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortQueueDecode.CSRPortQueueDecode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition accepted (s:Store.t) := low 7 (Store.acc 82681%num s) <> from_nat 7 107.
Lemma guard choices inputs start :
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 check choices start inputs accepted.
Proof.
 move=> Init Along prefix suffix previous sample states v Whole Run Valid Reset.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Pos:0 < size (rcons prefix sample) by rewrite size_rcons.
 have Hit:=CSRPortFrontendGate.CSRPortFrontendGate.predicate choices inputs start _ suffix states _ _ _
     Snap Init Along Whole Pos Run Valid Reset.
 move=> Op. have Z:=RFJointNoCustomOpcode.zero_81439 Snap Op.
 rewrite Z in Hit. discriminate.
Qed.
Print Assumptions guard.
End RFJointNoCustomLegal.
