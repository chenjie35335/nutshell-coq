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
 CSRPortGuardPolicy CSRPortHistoryUpdate CSRPortHistoryPairs CSRPortSyncCells CSRPortSoftware.
From NutFixed Require Import CSRPortSyncPhysical CSRPortGuardShape CSRPortDelegationShape
 CSRPortGuardShapeStep CSRPortGuardShapeHistory CSRPortGuardShapeEvidence.
Module CSRPortGuardClip.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPhysical.CSRPortPhysical
 CSRPortOpcode.CSRPortOpcode CSRPortPlainAccess.CSRPortPlainAccess CSRPortGuardPolicy.CSRPortGuardPolicy
 CSRPortSyncCells.CSRPortSyncCells CSRPortPhysicalEvidence.CSRPortPhysicalEvidence.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortSyncPhysical.CSRPortSyncPhysical.
Definition conditions x y f :=
 clean x y f 833 76583%num 0 /\
 limits x y f 833 76583%num EPC 20529%num /\
 limits x y f 773 76595%num VEC 19340%num.
Section Pair.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Theorem recover f init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 R.execute_samples choices 0 [::lo_module_0] 0%num xs start=Some older ->
 R.eval_module choices p0 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices p1 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 CSRPortHistoryPairs.CSRPortHistoryPairs.invSync (Some s0) s1 ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 conditions x y f -> restriction x y f.
Proof.
 move=> Init Trace EX Mid WB Prior Warm [Epc [Safe Limit]].
 have Ref:=CSRPortGuardShapeHistory.CSRPortGuardShapeHistory.actual v w u init start xs Init Trace EX Mid WB.
 have [Vec [IRQ0 EXC0]]:=CSRPortGuardShapeEvidence.CSRPortGuardShapeEvidence.shaped v w u
   (proj1 (proj2 Prior)) WB Warm Ref.
 have V:=CSRPortGuardShape.CSRPortGuardShape.vec _ Vec.
 have [I0 I1]:=CSRPortDelegationShape.CSRPortDelegationShape.interrupt
   (Store.acc 76589%num x) _ IRQ0 (proj1 (proj2 Ref)).
 have [E0 E1]:=CSRPortDelegationShape.CSRPortDelegationShape.exception
   (Store.acc 76591%num x) _ EXC0 (proj2 (proj2 Ref)).
 split;first exact Epc.
 split;first (move=> Hit;destruct f;try exact Logic.I;exact V).
 split;first exact Safe. split;first exact Limit.
 split.
 - unfold limits. move=> Hit. case:(requests_write f y);first exact (I1 _). exact I0.
 unfold limits. move=> Hit. case:(requests_write f y);first exact (E1 _). exact E0.
Qed.
End Pair.
Print Assumptions recover.
End CSRPortGuardClip.
