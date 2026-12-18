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

From NutFixed Require Import ActualEdgeSnapshot CSRPortPCXGate CSRPortCommitReady.
Module CSRPortPCWarm.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortCommitRegisters.EventPortCommitRegisters EventPortCommit.EventPortCommit CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma clock {choices phase previous inputs states} (v:edge_view choices phase previous inputs states) b
 {p j st} (u:edge_view choices p states j st) :
 TE.vtyp (data b) (view_types v)=Fuint 1 ->
 is_zero (Store.acc (reg b) (lane_store u))=false ->
 is_zero (Store.acc (reset b) (lane_store v))=true.
Proof.
 move=> T. rewrite (carry u b _ (view_root v)) (next v b).
 rewrite /body /ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
   !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 cbn [LoFirrtl.type_of_fexpr]. rewrite T. case: (is_zero (Store.acc (reset b) (lane_store v)));last by discriminate. reflexivity.
Qed.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Theorem warm:active y 11610%num=true ->active x 76042%num=false.
Proof.
 move=> Active. have /andP[_ /andP[A _]]:=bits1.
 have En:=from_reference (ActualEdgeSnapshot.snap u) (negbTE Active).
 have M:=live w ValidCommit u (CheckerRows.CheckerRows.wire (ActualEdgeSnapshot.snap w) _ _ A) En.
 cbn [data lane_store] in M.
 rewrite (path_value (ActualEdgeSnapshot.snap w) _ _ _ _ wb_valid) in M.
 have snap:=ActualEdgeSnapshot.snap v.
 have [T V]:=valid_mux snap.
 have Off:=clock v ValidWB w T (unfit _ _ (unfit _ _ M)).
 cbn [reset lane_store] in Off.
 by rewrite /active /lane_store (path_value snap _ _ _ _ CSRPortCommitReady.CSRPortCommitReady.reset_line)
    -(path_value snap _ _ _ _ CSRPortPCXGate.CSRPortPCXGate.rst) Off.
Qed.
End Triple.
Print Assumptions warm.
End CSRPortPCWarm.
