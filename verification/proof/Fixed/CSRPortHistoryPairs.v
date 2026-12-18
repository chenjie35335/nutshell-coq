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
Module CSRPortHistoryPairs.
Import CheckerRows.CheckerRows CSRPortResetRun.CSRPortResetRun CSRPortResetLift.CSRPortResetLift
 CSRPortHistoryUpdate.CSRPortHistoryUpdate CSRPortModeTime.CSRPortModeTime CSRPortPrefixWalk.CSRPortPrefixWalk.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma extract (a b:option Store.t -> Store.t -> Prop) p q s :
 monitored (fun t u=>a t u /\ b t u) p q s -> monitored a p q s /\ monitored b p q s.
Proof. unfold monitored. case:(C.state_at [::] s)=>[st|];first by move=> H. contradiction. Qed.
Definition invSync p s:=invTrap p s /\ invGuard p s.
Definition issueSync q s:=RequestsTrap.issue q s /\ RequestsGuard.issue q s.
Lemma idleSync q s : CSRPortActivity.CSRPortActivity.inactive q s -> issueSync q s.
Proof. move=> E. exact (conj (ActiveTrap.silence q s E) (ActiveGuard.silence q s E)). Qed.
Lemma nextSync choices phase previous sample (flag:bool) states older :
 (if flag then older=None else invSync older previous) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample flag=Some states ->
 gate older (if flag then None else Some previous) states ->
 monitored issueSync older (if flag then None else Some previous) states ->
 invSync (if flag then None else Some previous) states.
Proof.
 move=> I.
 have P:(if flag then older=None else invTrap older previous) by destruct flag;[exact I|exact (proj1 I)].
 have Q:(if flag then older=None else invGuard older previous) by destruct flag;[exact I|exact (proj2 I)].
 move=> Eval Gate Source.
 have [A B]:=extract RequestsTrap.issue RequestsGuard.issue older (if flag then None else Some previous) states Source.
 exact (conj (nextTrap _ _ _ _ flag _ older P Eval Gate A) (nextGuard _ _ _ _ flag _ older Q Eval Gate B)).
Qed.
Definition invState p s:=invStatus p s /\ invValue p s.
Definition issueState q s:=RequestsStatus.issue q s /\ RequestsValue.issue q s.
Lemma idleState q s : CSRPortActivity.CSRPortActivity.inactive q s -> issueState q s.
Proof. move=> E. exact (conj (ActiveStatus.silence q s E) (ActiveValue.silence q s E)). Qed.
Lemma nextState choices phase previous sample (flag:bool) states older :
 (if flag then older=None else invState older previous) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample flag=Some states ->
 gate older (if flag then None else Some previous) states ->
 monitored issueState older (if flag then None else Some previous) states ->
 invState (if flag then None else Some previous) states.
Proof.
 move=> I.
 have P:(if flag then older=None else invStatus older previous) by destruct flag;[exact I|exact (proj1 I)].
 have Q:(if flag then older=None else invValue older previous) by destruct flag;[exact I|exact (proj2 I)].
 move=> Eval Gate Source.
 have [A B]:=extract RequestsStatus.issue RequestsValue.issue older (if flag then None else Some previous) states Source.
 exact (conj (nextStatus _ _ _ _ flag _ older P Eval Gate A) (nextValue _ _ _ _ flag _ older Q Eval Gate B)).
Qed.
Definition needSync := CSRPortGroupClose.CSRPortGroupClose.need issueSync invSync.
Theorem priorSync choices rule inputs result :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs (needSync choices rule) ->
 windows choices inputs (fun start path s0 s1 s2 x y =>
   smaller choices rule start path s2 -> invSync (Some s0) s1).
Proof. exact (CSRPortGroupClose.CSRPortGroupClose.before issueSync invSync idleSync nextSync choices rule inputs result). Qed.
Print Assumptions priorSync.
Definition needState := CSRPortGroupClose.CSRPortGroupClose.need issueState invState.
Theorem priorState choices rule inputs result :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs (needState choices rule) ->
 windows choices inputs (fun start path s0 s1 s2 x y =>
   smaller choices rule start path s2 -> invState (Some s0) s1).
Proof. exact (CSRPortGroupClose.CSRPortGroupClose.before issueState invState idleState nextState choices rule inputs result). Qed.
Print Assumptions priorState.
Definition needIRQ := CSRPortGroupClose.CSRPortGroupClose.need RequestsIRQ.issue invIRQ.
Theorem priorIRQ choices rule inputs result :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs (needIRQ choices rule) ->
 windows choices inputs (fun start path s0 s1 s2 x y =>
   smaller choices rule start path s2 -> invIRQ (Some s0) s1).
Proof. exact (CSRPortGroupClose.CSRPortGroupClose.before RequestsIRQ.issue invIRQ ActiveIRQ.silence nextIRQ choices rule inputs result). Qed.
Print Assumptions priorIRQ.
End CSRPortHistoryPairs.
