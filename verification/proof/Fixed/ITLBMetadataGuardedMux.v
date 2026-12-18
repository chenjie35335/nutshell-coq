From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetadataGuardedMux.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Theorem references {choices phase previous sample states}(view:edge_view choices phase previous sample states)sink selector left right:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T selector)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))(LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp left(view_types view)=Fuint 121 -> TE.vtyp right(view_types view)=Fuint 121 ->
 (is_zero(Store.acc selector(lane_store view))=false -> TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc left(lane_store view))) ->
 (is_zero(Store.acc selector(lane_store view))=true -> TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc right(lane_store view))) ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc sink(lane_store view)).
Proof.
 move=> Present LeftType RightType Left Right.
 have[_ Word]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
  (view_types view)(lane_store view)sink _ (view_nodes view _ _ Present)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite LeftType RightType in Word.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Word.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite LeftType RightType in Word.
 cbn[Nat.max Nat.sub]in Word. rewrite !zext0 in Word.
 rewrite Word.
 case Selected:(is_zero(Store.acc selector(lane_store view))); repeat apply(TLBAccessedBits.TLBAccessedBits.fit_entry_good 121 _ Logic.eq_refl).
 - exact(Right Selected).
 - exact(Left Selected).
Qed.
Print Assumptions references.
End ITLBMetadataGuardedMux.
