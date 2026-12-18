From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot
 CSRPortOpcode CSRPortIssueOrigin CSRPortIssueRegisters CSRPortIssueCapture CSRPortQueueDecode
 CSRPortDecoderPaths CSRPortAccessOrigin.
From NutFixed Require CSRPortSelectedOrigin.
Module CSRPortAccessOwner.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortOpcode.CSRPortOpcode CSRPortIssueRegisters.CSRPortIssueRegisters
 CSRPortIssueCapture.CSRPortIssueCapture CSRPortQueueDecode.CSRPortQueueDecode.
Definition origin choices start path x f :=
 forall (xs:seq C.sample) i0 i1 i2 issue packet p,
 path=rcons (rcons (rcons xs i0) i1) i2 ->
 CSRPortIssueOrigin.CSRPortIssueOrigin.captured choices start xs issue ->
 (forall b, held b x = fresh b issue) ->
 from_queue choices start xs issue packet p ->
 pattern f (Store.acc (CSRPortDecoderPaths.CSRPortDecoderPaths.word p) packet) ->
 CSRPortAccessOrigin.CSRPortAccessOrigin.sources p packet.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma grant choices start path x f : origin choices start path x f ->
 CSRPortSelectedOrigin.CSRPortSelectedOrigin.clear_owner choices start path x f.
Proof.
 move=> Owner xs i0 i1 i2 issue packet p Eq Source Held Pushed Match.
 have Raw:=Owner _ _ _ _ _ _ _ Eq Source Held Pushed Match.
 have [phase [states [state [te [snap Value]]]]]:=source_snapshot _ _ _ _ _ _ Pushed.
 subst packet. exact (CSRPortAccessOrigin.CSRPortAccessOrigin.clear_origin snap p Raw).
Qed.
Print Assumptions grant.
End CSRPortAccessOwner.
