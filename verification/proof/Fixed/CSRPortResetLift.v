From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutFixed Require Import CSRPortResetFacts CSRPortResetRun CSRPortPairs CSRPortWrites CSRPortTrapLogic.
Module CSRPortResetLift.
Import ActualFlatEdgeView CheckerRows.CheckerRows CSRPortResetRun.CSRPortResetRun CSRPortWindow.CSRPortWindow.
Module Pairs := CSRPortPairs.CSRPortPairs.
Definition monitored (issue:option Store.t -> Store.t -> Prop)
 (older prev:option C.circuit_state) (states:C.circuit_state) :=
 match C.state_at [::] states with
 | Some st => issue (values older) (C.current_values st)
 | None => False
 end.
Definition requests issue choices inputs :=
 Pairs.protocol (monitored issue) choices (0%num) [::lo_module_0] inputs.
Lemma plain q p s : ready q p s -> CSRPortWrites.CSRPortWrites.control q p s.
Proof. move=> [[A [B [D [_ E]]]] _]. exact (conj A (conj B (conj D E))). Qed.
Section Restore.
Variables (issue:option Store.t -> Store.t -> Prop)
 (source:option C.circuit_state -> option C.circuit_state -> C.circuit_state -> Prop).
Hypothesis build : forall older prev states,
  gate older prev states -> monitored issue older prev states -> source older prev states.
Local Opaque lo_module_0_stmts R.eval_module.
Lemma lift_samples choices xs : forall k older prev,
 Pairs.quiet_samples gate choices k [::lo_module_0] (0%num) xs older prev ->
 Pairs.quiet_samples (monitored issue) choices k [::lo_module_0] (0%num) xs older prev ->
 Pairs.quiet_samples source choices k [::lo_module_0] (0%num) xs older prev.
Proof.
 elim: xs => [|x tail IH] k older prev Full Req; first exact I.
 move=> next Eval. have [Now More] := Full next Eval. have [A B] := Req next Eval.
 exact (conj (build older (Some prev) next Now A) (IH _ _ _ More B)).
Qed.
Lemma restore choices inputs result :
 generated_lo_run choices inputs = Some result -> 0 < R.input_count inputs ->
 requests issue choices inputs -> Pairs.protocol source choices (0%num) [::lo_module_0] inputs.
Proof.
 move=> Run Pos Req id ports stmts Found trace initial Init.
 have [A B] := positive_protocol choices inputs result Run Pos id ports stmts Found initial Init.
 have [D E] := Req id ports stmts Found initial Init.
 exact (conj (build None None initial A D) (lift_samples choices trace 0 None initial B E)).
Qed.
End Restore.
Print Assumptions restore.
End CSRPortResetLift.
