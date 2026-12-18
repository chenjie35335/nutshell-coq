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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUIdleCells CSRPortIFUValidBeat CSRPortIFURelayTypes.
Module CSRPortIFUIdleSignals.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m6003:check_node dictionary lo_module_0_stmt_95518.
Proof. vm_compute;reflexivity. Qed.
Lemma m6001:check_node dictionary lo_module_0_stmt_95519.
Proof. vm_compute;reflexivity. Qed.
Lemma p5783:chain S.table S.base regs 1 5783%num 6004%num [::96474].
Proof. vm_compute;reflexivity. Qed.
Lemma p5782:chain S.table S.base regs 1 5782%num 6002%num [::96475].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortIFUIdleCells.CSRPortIFUIdleCells.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFURelayTypes.CSRPortIFURelayTypes.widths snap).
Lemma zero b:Store.acc (mux b) x=[::false].
Proof.
 have [_ V6003]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m6003)) Logic.eq_refl.
 have [_ V6001]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m6001)) Logic.eq_refl.
 rewrite value_literal in V6003,V6001. by destruct b;unfold lane_store;cbn [mux];[rewrite V6003|rewrite V6001].
Qed.
Theorem next_bit b: Store.acc (reg b) (C.next_registers (view_state v))=[::false].
Proof.
 have T:=wt (mux b) 1 ltac:(destruct b;vm_compute;reflexivity).
 rewrite (next v b) /body (CSRPortIFUValidBeat.CSRPortIFUValidBeat.const_mux _ _ _ _ _ T) (zero b).
 by case:(is_zero _).
Qed.
End Edge.
Lemma current choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 forall phase before i after (v:edge_view choices phase before i after) b,
 ProtocolRun.execute choices start xs before ->
 Store.acc (reg b) (lane_store v)=[::false].
Proof.
 move=> Init phase before i after v b Trace.
 case/lastP: xs Trace=>[|xs sample] Trace.
 - change (Some start=Some before) in Trace. injection Trace as Eq. subst before.
   have [st [Root Z]]:=initial _ _ _ b Init. rewrite (carry v b _ Root). exact Z.
 - have [old [Prefix Ev]]:=ProtocolRun.split_last _ _ _ _ _ Trace.
   have [w _]:=successful_edge_view _ _ _ _ _ Ev.
   rewrite (carry v b _ (view_root w)). exact (next_bit w b).
Qed.
Theorem pins choices init start xs phase before i after (v:edge_view choices phase before i after):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs before ->
 Store.acc 5783%num (lane_store v)=[::false] /\ Store.acc 5782%num (lane_store v)=[::false].
Proof.
 move=> Init Trace.
 have A:=current _ _ _ _ Init _ _ _ _ v First Trace.
 have B:=current _ _ _ _ Init _ _ _ _ v Second Trace.
 unfold reg,lane_store in A,B.
 have snap:=ActualEdgeSnapshot.snap v.
 split.
 - refine (Logic.eq_trans (path_value snap _ _ _ _ p5783) _).
   exact (f_equal (C.fit (Fuint 1)) A).
 - refine (Logic.eq_trans (path_value snap _ _ _ _ p5782) _).
   exact (f_equal (C.fit (Fuint 1)) B).
Qed.
Print Assumptions pins.
End CSRPortIFUIdleSignals.
