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
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import EventPortSignals EventPortDelay.
From NutFixed Require Import CSRPortThreeView.
Module MemoryPayloadRetire.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma failed:
 is_zero (Store.acc 11610%num s)=false ->is_zero (Store.acc 75730%num s)=true ->
 Store.acc 19145%num s=from_nat 32 19.
Proof.
 move=> Valid Status.
 have /andP[_ /andP[_ /andP[_ /andP[B _]]]]:=EventPortSignals.EventPortSignals.widths.
 have [U X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortSignals.EventPortSignals.member lo_module_0_stmt_26307 ltac:(do 7 right;by left))) Logic.eq_refl.
 have [V Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortSignals.EventPortSignals.member lo_module_0_stmt_26308 ltac:(do 8 right;by left))) Logic.eq_refl.
 have [_ Z]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortSignals.EventPortSignals.member lo_module_0_stmt_26309 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in X. rewrite value_mux !value_ref in Y. rewrite value_ref in Z.
 cbn [L.type_of_fexpr] in U,V,X,Y,Z. rewrite (wire snap _ _ B) in U,X. change (TE.vtyp 75729%num te=Fuint 32) in U.
 rewrite U in V,Y. change (TE.vtyp 75728%num te=Fuint 32) in V.
 rewrite Z V Y Valid X Status. reflexivity.
Qed.
End Snapshot.
Section Three.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation ex := (lane_store v).
Local Notation obs := (lane_store u).
Definition instruction x y:=
 if is_zero (Store.acc 75730%num y) then from_nat 32 19
 else CSRPortThreeView.CSRPortThreeView.payload (C.fit (Fuint 64) (Store.acc 8408%num x)).
Theorem actual:is_zero (Store.acc 11610%num obs)=false ->
 Store.acc 19145%num obs=instruction ex obs.
Proof.
 move=> Live. unfold instruction. case Status:(is_zero (Store.acc 75730%num obs)).
 - exact (failed (PCPortRegisters.PCPortRegisters.snap u) Live Status).
 have [Fire _]:=EventPortCommit.EventPortCommit.commit_capture v w u Live.
 have [_ Transfer]:=EventPortDelay.EventPortDelay.instruction v w u Fire.
 have I:=EventPortSignals.EventPortSignals.instruction (PCPortRegisters.PCPortRegisters.snap u) Live Status.
 by rewrite I Transfer.
Qed.
End Three.
Print Assumptions actual.
End MemoryPayloadRetire.
