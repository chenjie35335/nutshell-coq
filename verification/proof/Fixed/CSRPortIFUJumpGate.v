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
From NutFixed Require Import CSRPortIFUFlagTypes .
Module CSRPortIFUJumpGate.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m81023:check_node dictionary lo_module_0_stmt_17517.
Proof. vm_compute;reflexivity. Qed.
Lemma m80819:check_node dictionary lo_module_0_stmt_17518.
Proof. vm_compute;reflexivity. Qed.
Lemma m80852:check_node dictionary lo_module_0_stmt_17519.
Proof. vm_compute;reflexivity. Qed.
Lemma p76115:chain S.table S.base regs 7 76115%num 8366%num [::23469].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUFlagTypes.CSRPortIFUFlagTypes.widths snap).
Theorem tags a b :
 NBitsDef.extract 3 3 (C.fit (Fuint 7) (Store.acc 8366%num x))=[::a] ->
 NBitsDef.extract 4 4 (C.fit (Fuint 7) (Store.acc 8366%num x))=[::b] ->
 Store.acc 80819%num x=[::~~a] /\ Store.acc 80852%num x=[::b].
Proof.
 move=> J G.
 have [T [P _]]:=RFJointBits.raw snap 81023%num 76115%num 3 3 m81023.
 have [_ [Q _]]:=RFJointBits.raw snap 80852%num 76115%num 4 4 m80852.
 have [_ V80819]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80819)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V80819. cbn [L.type_of_fexpr] in V80819.
 unfold lane_store in J,G |- *.
 rewrite (path_value snap _ _ _ _ p76115) J in P.
 rewrite (path_value snap _ _ _ _ p76115) G in Q.
 split;last exact Q.
 rewrite T P in V80819. by rewrite V80819;destruct a.
Qed.
End Edge.
Print Assumptions tags.
End CSRPortIFUJumpGate.
