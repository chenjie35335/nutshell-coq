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
 ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts.
From NutFixed Require Import CSRPortPlainInduct CSRPortResetRun CSRPortModeTime.
From NutFixed Require CSRPortPlainWalk.
From NutFixed Require Import CSRPortGroupWalk CSRPortResetLift CSRPortActivity CSRPortPrefixWalk
 RFPortObservation RFPortJoint RFPortJointCycle.
From NutFixed Require CSRPortGroupPrefix.
Module CSRPortGroupClose.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortResetRun.CSRPortResetRun CSRPortResetFacts.CSRPortResetFacts
 CSRPortWindow.CSRPortWindow CSRPortModeTime.CSRPortModeTime CSRPortResetLift.CSRPortResetLift
 CSRPortPrefixWalk.CSRPortPrefixWalk RFObservation.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Group.
Variable issue:option Store.t -> Store.t -> Prop.
Variable inv:option C.circuit_state -> C.circuit_state -> Prop.
Hypothesis idle : forall q s, CSRPortActivity.CSRPortActivity.inactive q s -> issue q s.
Hypothesis step : forall choices phase previous sample (flag:bool) states older,
 (if flag then older=None else inv older previous) ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample flag=Some states ->
 gate older (if flag then None else Some previous) states ->
 monitored issue older (if flag then None else Some previous) states ->
 inv (if flag then None else Some previous) states.
Definition need choices rule start path s0 s1 s2 x y :=
 smaller choices rule start path s2 -> inv (Some s0) s1 -> issue (Some x) y.
Definition done choices rule start path (_ _:C.circuit_state) s2 x y :=
 smaller choices rule start path s2 -> issue (Some x) y.
Lemma lift choices rule inputs :
 windows choices inputs (need choices rule) ->
 windows choices inputs (CSRPortGroupPrefix.CSRPortGroupPrefix.target issue inv choices rule).
Proof.
 move=> All start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Prior.
 have Step:=All _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short Prior.
 rewrite /monitored (view_root u) /values (view_root v).
 exact Step.
Qed.
Theorem before choices rule inputs result :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs (need choices rule) ->
 windows choices inputs (fun start path s0 s1 s2 x y =>
   smaller choices rule start path s2 -> inv (Some s0) s1).
Proof.
 move=> Run All start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short.
 have A:=lift _ _ _ All.
 have Earlier:checked choices rule start (rcons (rcons xs i0) i1) s1.
 { move=> history Logged. have RunWB:=WB.
   have WB0:R.eval_module choices (F.Cycle (size (rcons (rcons xs i0) i1))) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2.
   { rewrite !size_rcons. exact WB. }
   exact (Short _ _ (RFObservation.append _ _ _ _ _ _ _ _ Logged WB0 (view_root u))). }
 exact (CSRPortGroupPrefix.CSRPortGroupPrefix.prefix issue inv idle step _ _ _ _ _ Run A Init
   _ _ _ _ _ _ _ Split Trace EX Mid Earlier).
Qed.
Theorem close choices rule inputs result :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs (need choices rule) ->
 windows choices inputs (done choices rule).
Proof.
 move=> Run All start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short.
 have Prior:=before _ _ _ _ Run All _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short.
 exact (All _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short Prior).
Qed.
End Group.
Print Assumptions before.
Print Assumptions close.
End CSRPortGroupClose.
