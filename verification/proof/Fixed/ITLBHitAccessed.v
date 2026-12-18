From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits TLBFlagLogic ITLBHitFlagGood ITLBHitFlagValid ITLBHitMetadataValid ITLBHitMetadata ITLBMetadataLeaf ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBHitAccessed.
Import ActualFlatEdgeView ActualRegisterLane.
Theorem accessed choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->is_zero(Store.acc 6638%num(lane_store view))=false ->
 nth false(Store.acc 7028%num(lane_store view))6=true.
Proof.
 move=> Init Trace Hit.
 have Good:=ITLBHitFlagGood.ITLBHitFlagGood.good choices init start xs phase previous sample states view Init Trace.
 apply Good. rewrite(ITLBHitFlagValid.ITLBHitFlagValid.bit view).
 exact(ITLBHitMetadataValid.ITLBHitMetadataValid.valid view Hit).
Qed.
Print Assumptions accessed.
End ITLBHitAccessed.
