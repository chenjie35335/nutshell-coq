From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUWalkTypes CSRPortIFUFlags CSRPortCandidate CSRPortUnitRetire RFPortJointNoAGates.
Module CSRPortIFUWalkGate.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m79105:check_node dictionary lo_module_0_stmt_20134.
Proof. vm_compute;reflexivity. Qed.
Lemma m79161:check_node dictionary lo_module_0_stmt_20055.
Proof. vm_compute;reflexivity. Qed.
Lemma p76042:chain S.table S.base regs 1 76042%num 1297%num [::23538;94048].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortIFUFlags.CSRPortIFUFlags.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUWalkTypes.CSRPortIFUWalkTypes.widths snap).
Theorem inactive : Store.acc 8367%num x=from_nat 3 1 -> is_zero (Store.acc 76041%num x)=true.
Proof.
 move=> Unit. unfold lane_store in Unit |- *.
 case E:(is_zero (Store.acc 76041%num (C.current_values (view_state v))));first reflexivity.
 rewrite (proj1 (CSRPortUnitRetire.CSRPortUnitRetire.front snap)) in E.
 have [U _]:=CSRPortCandidate.CSRPortCandidate.ready _ _ _ (RFJointNoAGates.w8367 snap)
  (RFJointNoAGates.w8409 snap) (RFJointNoAGates.w8351 snap) E.
 by rewrite U in Unit.
Qed.
Theorem gates : is_zero (Store.acc 1297%num x)=true -> Store.acc 8367%num x=from_nat 3 1 ->
 is_zero (Store.acc 76042%num x)=true /\ is_zero (Store.acc 78033%num x)=true /\
 is_zero (Store.acc 78131%num x)=true /\ is_zero (Store.acc 78233%num x)=true /\
 is_zero (Store.acc 79105%num x)=true /\ is_zero (Store.acc 79161%num x)=true.
Proof.
 move=> Warm Unit.
 split.
 - rewrite /lane_store (path_value snap _ _ _ _ p76042) IBF91Cone.fit_one.
   move:Warm. unfold lane_store. generalize (Store.acc 1297%num (C.current_values (view_state v))). by move=>[|[|] xs].
 have Off:hit x 76041%num=false.
 { have N:=inactive Unit. rewrite /hit. move:N. generalize (Store.acc 76041%num x). by move=>[|[|] xs]. }
 have No:hit x 78529%num=false.
 { unfold hit. rewrite (g78529 v) /hit (g79255 v) /hit (g79257 v) Off. reflexivity. }
 have Z:hit x 79019%num=false by rewrite /hit (g79019 v) No.
 have B79105:=IBF91Cone.band_value _ _ _ _ 79105%num 79019%num 79116%num
    (wt 79019%num 1 ltac:(vm_compute;reflexivity))
    (wt 79116%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m79105)).
 have B79161:=IBF91Cone.band_value _ _ _ _ 79161%num 79019%num 79172%num
    (wt 79019%num 1 ltac:(vm_compute;reflexivity))
    (wt 79172%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m79161)).
 have A:Store.acc 79105%num x=[::hit x 79019%num && hit x 79116%num]:=proj2 B79105.
 have B:Store.acc 79161%num x=[::hit x 79019%num && hit x 79172%num]:=proj2 B79161.
 rewrite (g78033 v) (g78131 v) (g78233 v) A B Off Z. by repeat split.
Qed.
End Edge.
Print Assumptions gates.
End CSRPortIFUWalkGate.
