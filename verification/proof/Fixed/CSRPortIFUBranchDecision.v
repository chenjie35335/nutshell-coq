From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ValueFlowCertificates.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUBranchTypes CSRPortIFUBranchSelect RFPortJointClockPins.
Module CSRPortIFUBranchDecision.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m80788:check_node dictionary lo_module_0_stmt_17531.
Proof. vm_compute;reflexivity. Qed.
Lemma m80819:check_node dictionary lo_module_0_stmt_17518.
Proof. vm_compute;reflexivity. Qed.
Lemma m80999:check_node dictionary lo_module_0_stmt_17538.
Proof. vm_compute;reflexivity. Qed.
Lemma m81003:check_node dictionary lo_module_0_stmt_17539.
Proof. vm_compute;reflexivity. Qed.
Lemma m81001:check_node dictionary lo_module_0_stmt_17541.
Proof. vm_compute;reflexivity. Qed.
Lemma m80852:check_node dictionary lo_module_0_stmt_17519.
Proof. vm_compute;reflexivity. Qed.
Lemma p76119:chain S.table S.base regs 1 76119%num 76118%num [::23466].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUBranchTypes.CSRPortIFUBranchTypes.widths snap).
Definition one (i:VarOrder.T):=lsb (Store.acc i x).
Definition fall:=~~one 80788%num && one 80819%num.
Definition miss:=one 76119%num && one 80852%num &&
  (if fall then one 80999%num else ~~one 81003%num || one 81001%num).
Lemma bit i (W:size (Store.acc i x)= 1):Store.acc i x=[::one i].
Proof. rewrite /one; have [b B]:=RFJointClockPins.bit _ W; by rewrite B. Qed.
Theorem decision:Store.acc 80781%num x=[::miss] /\ Store.acc 80973%num x=[::fall].
Proof.
 have W80788:=wt 80788%num 1 ltac:(vm_compute;reflexivity).
 have [T80788 E80788]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80788)) Logic.eq_refl.
 have R80788:=bit 80788%num ltac:(by rewrite /lane_store E80788 -T80788 W80788 fit_uint_low size_low).
 have W80819:=wt 80819%num 1 ltac:(vm_compute;reflexivity).
 have [T80819 E80819]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80819)) Logic.eq_refl.
 have R80819:=bit 80819%num ltac:(by rewrite /lane_store E80819 -T80819 W80819 fit_uint_low size_low).
 have W80999:=wt 80999%num 1 ltac:(vm_compute;reflexivity).
 have [T80999 E80999]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80999)) Logic.eq_refl.
 have R80999:=bit 80999%num ltac:(by rewrite /lane_store E80999 -T80999 W80999 fit_uint_low size_low).
 have W81003:=wt 81003%num 1 ltac:(vm_compute;reflexivity).
 have [T81003 E81003]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m81003)) Logic.eq_refl.
 have R81003:=bit 81003%num ltac:(by rewrite /lane_store E81003 -T81003 W81003 fit_uint_low size_low).
 have W81001:=wt 81001%num 1 ltac:(vm_compute;reflexivity).
 have [T81001 E81001]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m81001)) Logic.eq_refl.
 have R81001:=bit 81001%num ltac:(by rewrite /lane_store E81001 -T81001 W81001 fit_uint_low size_low).
 have W76119:=wt 76119%num 1 ltac:(vm_compute;reflexivity).
 have R76119:=bit 76119%num ltac:(by rewrite /lane_store (path_value snap _ _ _ _ p76119) fit_uint_low size_low).
 have W80852:=wt 80852%num 1 ltac:(vm_compute;reflexivity).
 have [T80852 E80852]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80852)) Logic.eq_refl.
 have R80852:=bit 80852%num ltac:(by rewrite /lane_store E80852 -T80852 W80852 fit_uint_low size_low).
 have Facts:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (view_types v) x (CSRPortIFUBranchSelect.CSRPortIFUBranchSelect.frontier (one 80788%num) (one 80819%num) (one 80999%num) (one 81003%num) (one 81001%num) (one 76119%num) (one 80852%num)).
 {
   constructor;first exact (conj W80788 R80788).
   constructor;first exact (conj W80819 R80819).
   constructor;first exact (conj W80999 R80999).
   constructor;first exact (conj W81003 R81003).
   constructor;first exact (conj W81001 R81001).
   constructor;first exact (conj W76119 R76119).
   constructor;first exact (conj W80852 R80852).
   constructor. }
 split.
 - exact (proj2 (CSRPortIFUBranchSelect.CSRPortIFUBranchSelect.control_value v (one 80788%num) (one 80819%num) (one 80999%num) (one 81003%num) (one 81001%num) (one 76119%num) (one 80852%num) 80781%num (Fuint 1) _ Facts (or_introl Logic.eq_refl))).
 - exact (proj2 (CSRPortIFUBranchSelect.CSRPortIFUBranchSelect.control_value v (one 80788%num) (one 80819%num) (one 80999%num) (one 81003%num) (one 81001%num) (one 76119%num) (one 80852%num) 80973%num (Fuint 1) _ Facts (or_intror (or_introl Logic.eq_refl)))).
Qed.
End Edge.
Print Assumptions decision.
End CSRPortIFUBranchDecision.
