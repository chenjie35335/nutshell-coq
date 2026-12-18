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
From NutFixed Require Import CSRPortResetRun CSRPortResetLift CSRPortRequestsTrap CSRPortRequestsState
 CSRPortActiveTrap CSRPortActiveState CSRPortTrap CSRPortGuard CSRPortIRQ CSRPortValue CSRPortStatus
 CSRPortTrapEdges CSRPortGuardEdges CSRPortIRQTrace CSRPortValueTrace CSRPortStatusTrace CSRPortStatusShape
 CSRPortTrapSources CSRPortGuardSources CSRPortIRQMasks CSRPortValueMasks CSRPortStatusMasks.
From NutFixed Require Import CSRPortHistoryUpdate CSRPortActivity CSRPortModeTime CSRPortPrefixWalk CSRPortGroupClose.
From NutFixed Require Import RFPortObservation RFPortJoint RFPortJointCycle
 CSRPortHistoryPairs CSRPortPhysical CSRPortStored CSRPortGroupPrefix.
From NutFixed Require Import CSRPortAllPrior CSRPortBalance CSRPortPrefixWalk.
Module CSRPortLedger.
Import CSRPortBalance.CSRPortBalance CSRPortPrefixWalk.CSRPortPrefixWalk.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortHistoryUpdate.CSRPortHistoryUpdate CSRPortModeTime.CSRPortModeTime
 CSRPortHistoryPairs.CSRPortHistoryPairs RFObservation.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition request choices rule (issue:option Store.t -> Store.t -> Prop)
 (inv:option C.circuit_state -> C.circuit_state -> Prop) start path s0 s1 s2 x y :=
 smaller choices rule start path s2 -> inv (Some s0) s1 -> mode x y -> issue (Some x) y.
Definition controls choices rule inputs :=
 windows choices inputs (fun start path _ _ final x y =>
   smaller choices rule start path final -> mode x y).
Definition sources choices rule inputs :=
 windows choices inputs pulse /\
 windows choices inputs (request choices rule issueSync invSync) /\
 windows choices inputs (request choices rule issueState invState) /\
 windows choices inputs (request choices rule RequestsIRQ.issue invIRQ).
Theorem close choices rule inputs result :
 generated_lo_run choices inputs=Some result -> sources choices rule inputs ->
 controls choices rule inputs /\ CSRPortAllPrior.CSRPortAllPrior.rules choices rule inputs.
Proof.
 move=> Run [Events [Sync [State IRQ]]].
 have Both:windows choices inputs (response choices rule).
 { move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short [Guard Stat] Mode.
   split.
   - exact (Sync _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short Guard Mode).
   exact (State _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short Stat Mode). }
 have Walk:=CSRPortBalance.CSRPortBalance.walk _ _ _ _ Run Both Events.
 have Modes:controls choices rule inputs.
 { move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short.
   exact (proj1 (proj2 (Walk _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short))). }
 split;first exact Modes. split;last split.
 - move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Prior.
   exact (Sync _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short Prior
      (Modes _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short)).
 - move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Prior.
   exact (IRQ _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short Prior
      (Modes _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short)).
 - move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Prior.
   exact (State _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short Prior
      (Modes _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short)).
Qed.
Print Assumptions close.
End CSRPortLedger.
