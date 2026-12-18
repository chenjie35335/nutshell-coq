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
From NutFixed Require Import CSRPortIFUPredictTypes CSRPortPCIBFPorts CSRPortPCIBFForecast CSRPortIFUCursor CSRPortIFUControl CSRPortPCFIFO.
Module CSRPortIFUPredictRoute.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m87121:check_node dictionary lo_module_0_stmt_9466.
Proof. vm_compute;reflexivity. Qed.
Lemma m87120:check_node dictionary lo_module_0_stmt_9468.
Proof. vm_compute;reflexivity. Qed.
Lemma m87118:check_node dictionary lo_module_0_stmt_9467.
Proof. vm_compute;reflexivity. Qed.
Lemma m87117:check_node dictionary lo_module_0_stmt_9469.
Proof. vm_compute;reflexivity. Qed.
Lemma m87119:check_node dictionary lo_module_0_stmt_9465.
Proof. vm_compute;reflexivity. Qed.
Lemma m87107:check_node dictionary lo_module_0_stmt_9470.
Proof. vm_compute;reflexivity. Qed.
Lemma m87108:check_node dictionary lo_module_0_stmt_9482.
Proof. vm_compute;reflexivity. Qed.
Lemma m87106:check_node dictionary lo_module_0_stmt_9483.
Proof. vm_compute;reflexivity. Qed.
Lemma m87105:check_node dictionary lo_module_0_stmt_9484.
Proof. vm_compute;reflexivity. Qed.
Lemma m87044:check_node dictionary lo_module_0_stmt_9485.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFForecast.CSRPortPCIBFForecast.
Definition sequential x:=put (inc (Store.acc 87051%num x)
 (if is_zero (NBitsDef.extract 1 1 (Store.acc 87051%num x)) then 4 else 2)).
Definition use_predict x:=~~is_zero (Store.acc 87032%num x) ||
 (~~is_zero (Store.acc 87104%num x) && is_zero (Store.acc 87103%num x)).
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUPredictTypes.CSRPortIFUPredictTypes.widths snap).
Theorem prediction:
 CSRPortPCFIFO.CSRPortPCFIFO.clear x=false ->
 use_predict x=false ->
 CSRPortIFUCursor.CSRPortIFUCursor.predicted x=sequential x.
Proof.
 move=> Clear No.
 have W:=wt 87051%num 39 ltac:(vm_compute;reflexivity).
 have A:=add2 snap 87121%num 87051%num 87118%num m87121 m87118 W.
 have B:=add4 snap 87120%num 87051%num 87117%num m87120 m87117 W.
 have [_ [Bit _]]:=RFJointBits.raw snap 87119%num 87051%num 1 1 m87119.
 have Seq:=select snap 87107%num 87119%num 87118%num 87117%num _ _ m87107 A B.
 have [_ V87108]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87108)) Logic.eq_refl.
 have R:=wt 87109%num 39 ltac:(vm_compute;reflexivity).
 have L0:=proj1 Seq.
 rewrite (CSRPortIFUCursor.CSRPortIFUCursor.choice _ _ _ _ _ L0 R) value_ref in V87108.
 cbn [L.type_of_fexpr] in V87108. rewrite L0 R maxnn (proj2 Seq) in V87108.
 have Mix:field (view_types v) (C.current_values (view_state v)) 87108%num
  (opt (C.current_values (view_state v)) 87103%num
  (opt (C.current_values (view_state v)) 87119%num (inc (Store.acc 87051%num (C.current_values (view_state v))) 2)
   (inc (Store.acc 87051%num (C.current_values (view_state v))) 4)) (Store.acc 87109%num (C.current_values (view_state v)))).
 { split;first exact (wt 87108%num 39 ltac:(vm_compute;reflexivity)).
   rewrite V87108 /opt /put. by case:(is_zero (Store.acc 87103%num _));rewrite ?fit_idempotent. }
 have Use:=select snap 87106%num 87104%num 87108%num 87107%num _ _ m87106 Mix Seq.
 have Late:=select_wire snap 87105%num 87032%num 87030%num 87106%num _ m87105
  (wt 87030%num 39 ltac:(vm_compute;reflexivity)) Use.
 have [_ Out]:=select_wire snap 87044%num 81799%num 81801%num 87105%num _ m87044
  (wt 81801%num 39 ltac:(vm_compute;reflexivity)) Late.
 have Ctrl:=CSRPortIFUControl.CSRPortIFUControl.redirected v.
 unfold lane_store in Ctrl,Clear,No |- *.
 rewrite /CSRPortIFUCursor.CSRPortIFUCursor.predicted /CSRPortIFUCursor.CSRPortIFUCursor.fit
  Out /opt Ctrl Clear Bit /put fit_idempotent /sequential /put.
 unfold use_predict in No.
 case:(is_zero (Store.acc 87032%num _)) No;last discriminate.
 case:(is_zero (Store.acc 87104%num _));case:(is_zero (Store.acc 87103%num _));try discriminate;
 by case:(is_zero (NBitsDef.extract 1 1 _)).
Qed.
End Edge.
Print Assumptions prediction.
End CSRPortIFUPredictRoute.
