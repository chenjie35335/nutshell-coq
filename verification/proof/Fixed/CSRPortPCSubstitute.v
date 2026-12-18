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
From NutFixed Require Import CSRPortIFUBranchAdvance EventPortSignals EventPortDelay PCPortReference.
From NutFixed Require Import CSRPortPCActualSize.
Module CSRPortPCSubstitute.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows
 ActualFlatEdgeView ActualRegisterLane CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma substituted {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in
 is_zero (Store.acc 11610%num s)=false ->is_zero (Store.acc 75730%num s)=true ->
 Store.acc 19145%num s=from_nat 32 19.
Proof.
 move=> s Valid Status. unfold s in Valid,Status |- *.
 have /andP[_ /andP[_ /andP[_ /andP[B _]]]]:=EventPortSignals.EventPortSignals.widths.
 have [U X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortSignals.EventPortSignals.member lo_module_0_stmt_26307 ltac:(do 7 right;by left))) Logic.eq_refl.
 have [V Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortSignals.EventPortSignals.member lo_module_0_stmt_26308 ltac:(do 8 right;by left))) Logic.eq_refl.
 have [_ Z]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortSignals.EventPortSignals.member lo_module_0_stmt_26309 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in X. rewrite value_mux !value_ref in Y. rewrite value_ref in Z.
 cbn [L.type_of_fexpr] in U,V,X,Y,Z. rewrite (wire snap _ _ B) in U,X. change (TE.vtyp 75729%num te=Fuint 32) in U.
 rewrite U in V,Y. change (TE.vtyp 75728%num te=Fuint 32) in V.
 rewrite Z V Y Valid X Status. reflexivity.
Qed.
Theorem actual {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1) (u:edge_view choices p2 s1 i2 s2):
 is_zero (Store.acc 11610%num (lane_store u))=false ->
 (is_zero (Store.acc 19533%num (lane_store u))=small (lane_store v) <->
  (is_zero (Store.acc 75730%num (lane_store u))=true -> small (lane_store v)=false)).
Proof.
 move=> Live. case Status:(is_zero (Store.acc 75730%num (lane_store u))).
 - have Snap:=ActualEdgeSnapshot.snap u.
   have Eq:=substituted Snap Live Status.
   rewrite /lane_store (CSRPortPCActualSize.CSRPortPCActualSize.size_bit Snap) Eq.
   change (false=small (lane_store v) <-> (true=true ->small (lane_store v)=false)).
   split;first by move=> <-. by move=> H;rewrite (H Logic.eq_refl).
 rewrite (CSRPortPCActualSize.CSRPortPCActualSize.actual v w u Live Status).
 split;last by move=> _. by move=> _ E;discriminate E.
Qed.
Print Assumptions actual.
End CSRPortPCSubstitute.
