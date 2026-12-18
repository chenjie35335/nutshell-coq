From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel CheckerWiring UpdatedStatic TLBExecution ActualEdgeSnapshot
 CSRPortIFUCachePulse CSRPortIFUCacheCycle CSRPortIFUCacheExit CSRPortIFUCacheIngress CSRPortIFUFlow
 CSRPortPCFIFO CSRPortPCFetchFrontier ForwardNodes IBF91Cone.
Module CSRPortIFUCacheRuntime.
Export SharedCircuitAliases.ExportCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUCachePulse.CSRPortIFUCachePulse
 CSRPortIFUCacheCycle.CSRPortIFUCacheCycle CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCFetchFrontier.CSRPortPCFetchFrontier
 CSRPortIFUCacheExit.CSRPortIFUCacheExit CSRPortIFUCacheIngress.CSRPortIFUCacheIngress ForwardNodes.ForwardNodes.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation y:=(C.next_registers (view_state v)).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation accepted:=(CSRPortIFUFlow.CSRPortIFUFlow.take x).
Lemma cleared:Store.acc 2%num x=[::cold x] -> reset x=cold x.
Proof.
 move=> Bit. unfold lane_store in Bit.
 rewrite /reset /lane_store (path_value snap _ _ _ _ p157) Bit. by case:(cold _).
Qed.
Theorem observed init start xs:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 sane x -> report x y (clear x) accepted (enq x).
Proof.
 move=> Init Trace Safe.
 have Live:Store.acc 185%num x=[::lsb (Store.acc 5596%num x)].
 { by rewrite /lane_store (path_value snap _ _ _ _ p185) IBF91Cone.fit_one. }
 have Ready:=returns v.
 have Step:=physical _ _ _ _ _ _ _ _ v _ _ _ Init Trace (flushes v) Ready Live.
 have [In Edge]:=arrivals v.
 refine (transfer _ _ _ _ _ (lsb (Store.acc 81802%num x)) Step _ _ _ (sent v) Safe).
 - by rewrite /incoming In.
 - move=> Take. exact (Edge (negbTE Take)).
 - by rewrite /send Ready Live.
Qed.
End Edge.
Print Assumptions observed.
End CSRPortIFUCacheRuntime.
