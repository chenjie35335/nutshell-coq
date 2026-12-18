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

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import DUTAdd64Cone.
From NutFixed Require RFPortCSRBinding ForwardNodes.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import FixedCSRReadResult FixedCSRReadPorts FixedCSRPrefixWires FixedCSRPresence
 FixedCSRXLen CSRPortPlainRead CSRPortOpcode.
From NutFixed Require Import CSRPortPhysical CSRPortStored CSRPortUniform CSRPortGuardMasks CSRPortOldBank.
From NutFixed Require Import CSRPortPhysicalEvidence CSRPortSelectors CSRPortPlainAccess CSRPortWritePolicy
 CSRPortStatusPolicy CSRPortHistoryUpdate CSRPortHistoryPairs CSRPortStatePair CSRPortStateBranches CSRPortSoftware CSRPortViewEvidence CSRPortViews.
Module CSRPortStatePhysical.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPhysical.CSRPortPhysical
 CSRPortOpcode.CSRPortOpcode CSRPortPlainAccess.CSRPortPlainAccess CSRPortStatusPolicy.CSRPortStatusPolicy
 CSRPortStatePair.CSRPortStatePair CSRPortPhysicalEvidence.CSRPortPhysicalEvidence.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.

Definition restriction x y f :=
 CSRPortStateBranches.CSRPortStateBranches.Status.safety x y f 256 Supervisor /\
 CSRPortStateBranches.CSRPortStateBranches.Status.safety x y f 768 Machine.
Section Pair.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Theorem derive f :
 CSRPortHistoryPairs.CSRPortHistoryPairs.invState (Some s0) s1 ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 CSRPortSelectors.CSRPortSelectors.aligned x y ->
 selected y -> restriction x y f ->

 CSRPortOldBank.CSRPortOldBank.prior x y f /\ safety x y f.
Proof.
 move=> [[Status _] [Value _]] WB Warm [Same [Len _]] [n [Member Hit]] [Sup Mach].
 have Addr:=selected_address y n Len Hit.
 split.
 - unfold addresses in Member. cbn [List.In] in Member.
   destruct Member as [E|[E|[E|[E|E]]]];last contradiction.
   + rewrite -E in Hit Addr. exact (CSRPortViewEvidence.CSRPortViewEvidence.projected v w u CSRPortViews.CSRPortViews.Sstatus f Status Warm WB Addr).
   + rewrite -E in Hit Addr. exact (unmasked v w u CSRPortUniform.CSRPortUniform.UMstatus f Status Warm WB Addr).
   + rewrite -E in Hit Addr. exact (unmasked v w u CSRPortUniform.CSRPortUniform.UStval f Value Warm WB Addr).
   + rewrite -E in Hit Addr. exact (unmasked v w u CSRPortUniform.CSRPortUniform.UMtval f Value Warm WB Addr).
 split;first exact Sup.
 split;first exact Mach.
 split;first exact (fun H _=>unmasked_dut v CSRPortUniform.CSRPortUniform.UStval (Logic.eq_trans Same (selected_address y 323 Len H))).
 exact (fun H _=>unmasked_dut v CSRPortUniform.CSRPortUniform.UMtval (Logic.eq_trans Same (selected_address y 835 Len H))).
Qed.
End Pair.
Print Assumptions derive.
End CSRPortStatePhysical.
