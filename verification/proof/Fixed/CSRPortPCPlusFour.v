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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUBranchSteps CSRPortPCIBFForecast CSRPortPCIBFPorts.
Module CSRPortPCPlusFour.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m76548:check_node dictionary lo_module_0_stmt_22965.
Proof. vm_compute;reflexivity. Qed.
Lemma m76528:check_node dictionary lo_module_0_stmt_22966.
Proof. vm_compute;reflexivity. Qed.
Lemma p75907:chain S.table S.base regs 39 75907%num 8407%num [::23636].
Proof. vm_compute;reflexivity. Qed.
Lemma p76034:chain S.table S.base regs 39 76034%num 8407%num [::23545].
Proof. vm_compute;reflexivity. Qed.
Lemma leaf:S.lookup 75907%num S.table=None.
Proof. vm_compute;reflexivity. Qed.
Lemma base:TE.vtyp 75907%num S.base=Fuint 39.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortPCIBFForecast.CSRPortPCIBFForecast CSRPortPCIBFPorts.CSRPortPCIBFPorts.
Theorem sources {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in
 Store.acc 76528%num s=put (inc (put (Store.acc 8407%num s)) 4) /\
 Store.acc 76034%num s=put (Store.acc 8407%num s).
Proof.
 move=> s. have W:=Logic.eq_trans (S.frame snap _ leaf) base.
 have [_ A]:=add4 snap 76548%num 75907%num 76528%num m76548 m76528 W.
 split;last exact (path_value snap _ _ _ _ p76034).
 by unfold s,put;rewrite A (path_value snap _ _ _ _ p75907).
Qed.
Print Assumptions sources.
End CSRPortPCPlusFour.
