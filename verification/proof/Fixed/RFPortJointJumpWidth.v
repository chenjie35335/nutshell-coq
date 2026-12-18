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
From NutFixed Require Import CSRPortIFUBranchAdvance CSRPortThreeView EventPortSignals.
Module RFJointJumpWidth.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Import CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.
Lemma m80960:check_node dictionary lo_module_0_stmt_17578.
Proof. vm_compute;reflexivity. Qed.
Lemma same b t :
 extract 1 0 (C.fit (Fuint 32) (extract 31 0 t))=[::b;true] ->
 (extract 1 0 t != [::true;true])= ~~b.
Proof.
 rewrite -(@low_as_extract 32 t Logic.eq_refl) fit_uint_low (low_low _ (leqnn 32)) /extract.
 rewrite (low_low _ (Logic.eq_refl true:2<=32)).
 move=> ->. by case:b.
Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp.
Section Run.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Theorem actual b:
 is_zero (Store.acc 11610%num (lane_store u))=false ->
 Store.acc 19145%num (lane_store u)<>from_nat 32 19 ->
 extract 1 0 (Store.acc 19145%num (lane_store u))=[::b;true] ->
 Store.acc 80960%num x=[::b].
Proof.
 move=> Live NZ Bits.
 have [Commit _]:=CSRPortThreeView.CSRPortThreeView.committed v w u Live NZ.
 rewrite Commit in Bits.
 have Alias:=path_value snap _ _ _ _ EventPortSignals.EventPortSignals.dut.
 have Hold:small x= ~~b.
 { unfold small,lane_store. rewrite -Alias. exact (same b _ Bits). }
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80960)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in E. cbn [L.type_of_fexpr] in E.
 rewrite (CSRPortIFUBranchSteps.CSRPortIFUBranchSteps.widths snap 80785%num 1 ltac:(vm_compute;reflexivity)) in E.
 have B:=compressed v. rewrite Hold in B. unfold lane_store in B |- *. rewrite E B. by destruct b.
Qed.
End Run.
Print Assumptions actual.
End RFJointJumpWidth.
