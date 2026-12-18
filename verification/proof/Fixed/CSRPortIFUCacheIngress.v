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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUCacheMarkTypes CSRPortIFURouteTypes CSRPortIFUClean CSRPortIFUDirect CSRPortIFUTagResponse CSRPortPCIBFCommands.
Module CSRPortIFUCacheIngress.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m5672:check_node dictionary lo_module_0_stmt_96892.
Proof. vm_compute;reflexivity. Qed.
Lemma m5630:check_node dictionary lo_module_0_stmt_96956.
Proof. vm_compute;reflexivity. Qed.
Lemma m5669:check_node dictionary lo_module_0_stmt_96895.
Proof. vm_compute;reflexivity. Qed.
Import CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.
Lemma p187:chain S.table S.base regs 1 187%num 5597%num [::97001].
Proof. vm_compute;reflexivity. Qed.
Lemma p157:chain S.table S.base regs 1 157%num 2%num [::102799].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUCacheMarkTypes.CSRPortIFUCacheMarkTypes.widths snap).
Lemma flushes:Store.acc 140%num x=[::clear x;clear x].
Proof.
 have D:=proj2 (CSRPortIFUClean.CSRPortIFUClean.pulses v). unfold lane_store in D.
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ CSRPortIFUClean.CSRPortIFUClean.p139) Logic.eq_refl.
 rewrite value_mux value_ref !value_literal D in W.
 rewrite /lane_store (path_value snap _ _ _ _ CSRPortIFUClean.CSRPortIFUClean.p140) W. by case:(clear _).
Qed.
Lemma arrivals:Store.acc 5669%num x=[:: (~~is_zero (Store.acc 5630%num x) && ~~clear x)] /\
 (is_zero (Store.acc 5630%num x)=false ->lsb (Store.acc 5597%num x)=true).
Proof.
 have W:=CSRPortIFURouteTypes.CSRPortIFURouteTypes.widths snap 156%num 1 ltac:(vm_compute;reflexivity).
 have H:=wt 187%num 1 ltac:(vm_compute;reflexivity).
 have [_ A]:=IBF91Cone.band_value _ _ _ _ 5630%num 187%num 156%num H W (S.nodes snap _ _ (find_member _ m5630)).
 have [T B]:=IBF91Cone.band_value _ _ _ _ 5672%num 187%num 156%num H W (S.nodes snap _ _ (find_member _ m5672)).
 have [_ D]:=IBF91Cone.band_value _ _ _ _ 5669%num 5672%num 5671%num T
   (wt 5671%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m5669)).
 have G:=CSRPortIFUClean.CSRPortIFUClean.guard v. unfold lane_store in G.
 rewrite /lane_store D B A G (path_value snap _ _ _ _ p187) IBF91Cone.fit_one.
 cbn [lsb head]. by case:(lsb (Store.acc 5597%num _));case:(lsb (Store.acc 156%num _));split.
Qed.
End Edge.
Print Assumptions arrivals.
End CSRPortIFUCacheIngress.
