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

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortPlainWalk CSRPortPlainInduct CSRPortResetRun CSRPortResetLift
 CSRPortRequestsPlain RFPortJoint CSRPortPairs CSRPortSeal CSRPortPrefixWalk.
Module CSRPortSealPlain.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPlainWalk.CSRPortPlainWalk
 CSRPortPlainInduct.CSRPortPlainInduct CSRPortResetRun.CSRPortResetRun CSRPortResetLift.CSRPortResetLift.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition joint_history choices inputs result :=
 exists accept, RFJoint.proved accept /\ CSRPortSeal.CSRPortSeal.history accept choices inputs result /\
 windows choices inputs (CSRPortPrefixWalk.CSRPortPrefixWalk.target choices accept).
Lemma all_steps choices inputs result :
 generated_lo_run choices inputs=Some result -> joint_history choices inputs result -> windows choices inputs target.
Proof.
 move=> Run [accept [Valid [Prior Pool]]] start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Short:=CSRPortSeal.CSRPortSeal.shorter _ _ _ _ Run Valid Prior _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 exact (Pool _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short).
Qed.
Lemma project_samples issue
 (pr:forall older prev states, requests3 older prev states -> monitored issue older prev states)
 choices xs :
 forall k older prev, Pair.quiet_samples requests3 choices k [::lo_module_0] 0%num xs older prev ->
 Pair.quiet_samples (monitored issue) choices k [::lo_module_0] 0%num xs older prev.
Proof.
 elim:xs=>[|x tail IH] k older prev Req;first exact Logic.I.
 move=> next Eval. have [A B]:=Req next Eval.
 exact (conj (pr _ _ _ A) (IH _ _ _ B)).
Qed.
Theorem project issue
 (pr:forall older prev states, requests3 older prev states -> monitored issue older prev states)
 choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs result -> 0 < R.input_count inputs ->
 requests issue choices inputs.
Proof.
 move=> Run Along Source Pos id ports statements Found trace init Eval.
 have All:=all_steps _ _ _ Run Source.
 have Check:=walk _ _ _ Run Pos All.
 have [A B]:=inductive_requests _ _ _ Run Pos Check _ _ _ Found init Eval.
 exact (conj (pr _ _ _ A) (project_samples issue pr choices trace _ _ _ B)).
Qed.
Lemma relaxed choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs -> joint_history choices inputs result ->
 RequestsRelaxed.request_protocol choices inputs.
Proof. exact (project _ (fun a b c h=>proj1 h) choices inputs result). Qed.
Lemma addr choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs -> joint_history choices inputs result ->
 RequestsAddr.request_protocol choices inputs.
Proof. exact (project _ (fun a b c h=>proj1 (proj2 h)) choices inputs result). Qed.
Lemma config choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs -> joint_history choices inputs result ->
 RequestsConfig.request_protocol choices inputs.
Proof. exact (project _ (fun a b c h=>proj2 (proj2 h)) choices inputs result). Qed.
Print Assumptions all_steps.
Print Assumptions project.
End CSRPortSealPlain.
