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
From NutFixed Require Import CSRPortGroupWalk CSRPortHistoryPairs RFPortJoint RFPortJointDynamic CSRPortStrictPrior.
Module CSRPortSeal.
Import CheckerRows.CheckerRows CSRPortModeTime.CSRPortModeTime CSRPortHistoryPairs.CSRPortHistoryPairs
 LoRunPrefixSamples.LoRunPrefixSamples CSRPortPrefixWalk.CSRPortPrefixWalk.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition history outgoing choices inputs result :=
 exists incoming, RFJointDynamic.realizes incoming outgoing /\
 CSRPortStrictPrior.CSRPortStrictPrior.requests incoming outgoing choices inputs result.
Lemma shorter outgoing choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJoint.proved outgoing -> history outgoing choices inputs result ->
 windows choices inputs (fun start path _ _ final _ _=>smaller choices outgoing start path final).
Proof.
 move=> Run Valid [incoming [Policy Prior]] start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Path:samples inputs=cat (rcons (rcons (rcons xs i0) i1) i2) rest.
 { by rewrite Split -!cats1 -!mathcomp.ssreflect.seq.catA. }
 exact (CSRPortStrictPrior.CSRPortStrictPrior.smaller incoming outgoing choices inputs result
   Run Valid Policy Prior _ _ _ Init Path s2).
Qed.
Theorem readyTrap accept choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJoint.proved accept -> history accept choices inputs result ->
 windows choices inputs (needSync choices accept) ->
 RequestsTrap.request_protocol choices inputs.
Proof.
 move=> Run Valid Hist Need Positive.
 apply (CSRPortGroupWalk.CSRPortGroupWalk.walk RequestsTrap.issue ActiveTrap.silence choices inputs result Run Positive).
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Short:=shorter _ _ _ _ Run Valid Hist start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Inv:=priorSync _ _ _ _ Run Need start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short.
 have Request:=Need start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Inv.
 exact (proj1 Request).
Qed.
Print Assumptions readyTrap.
Theorem readyGuard accept choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJoint.proved accept -> history accept choices inputs result ->
 windows choices inputs (needSync choices accept) ->
 RequestsGuard.request_protocol choices inputs.
Proof.
 move=> Run Valid Hist Need Positive.
 apply (CSRPortGroupWalk.CSRPortGroupWalk.walk RequestsGuard.issue ActiveGuard.silence choices inputs result Run Positive).
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Short:=shorter _ _ _ _ Run Valid Hist start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Inv:=priorSync _ _ _ _ Run Need start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short.
 have Request:=Need start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Inv.
 exact (proj2 Request).
Qed.
Print Assumptions readyGuard.
Theorem readyStatus accept choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJoint.proved accept -> history accept choices inputs result ->
 windows choices inputs (needState choices accept) ->
 RequestsStatus.request_protocol choices inputs.
Proof.
 move=> Run Valid Hist Need Positive.
 apply (CSRPortGroupWalk.CSRPortGroupWalk.walk RequestsStatus.issue ActiveStatus.silence choices inputs result Run Positive).
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Short:=shorter _ _ _ _ Run Valid Hist start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Inv:=priorState _ _ _ _ Run Need start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short.
 have Request:=Need start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Inv.
 exact (proj1 Request).
Qed.
Print Assumptions readyStatus.
Theorem readyValue accept choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJoint.proved accept -> history accept choices inputs result ->
 windows choices inputs (needState choices accept) ->
 RequestsValue.request_protocol choices inputs.
Proof.
 move=> Run Valid Hist Need Positive.
 apply (CSRPortGroupWalk.CSRPortGroupWalk.walk RequestsValue.issue ActiveValue.silence choices inputs result Run Positive).
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Short:=shorter _ _ _ _ Run Valid Hist start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Inv:=priorState _ _ _ _ Run Need start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short.
 have Request:=Need start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Inv.
 exact (proj2 Request).
Qed.
Print Assumptions readyValue.
Theorem readyIRQ accept choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJoint.proved accept -> history accept choices inputs result ->
 windows choices inputs (needIRQ choices accept) ->
 RequestsIRQ.request_protocol choices inputs.
Proof.
 move=> Run Valid Hist Need Positive.
 apply (CSRPortGroupWalk.CSRPortGroupWalk.walk RequestsIRQ.issue ActiveIRQ.silence choices inputs result Run Positive).
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Short:=shorter _ _ _ _ Run Valid Hist start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Inv:=priorIRQ _ _ _ _ Run Need start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short.
 have Request:=Need start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Inv.
 exact (Request).
Qed.
Print Assumptions readyIRQ.
End CSRPortSeal.
