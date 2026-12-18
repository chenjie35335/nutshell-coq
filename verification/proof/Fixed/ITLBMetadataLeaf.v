From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetadataLeaf.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Theorem reference {choices phase previous sample states}(view:edge_view choices phase previous sample states)sink source:
 List.In(@Snode VarOrder.T sink(@Eref VarOrder.T source))(LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp source(view_types view)=Fuint 121 ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc source(lane_store view)) ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc sink(lane_store view)).
Proof.
 move=> Present Typ Good.
 have[_ Word]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)sink _ (view_nodes view _ _ Present)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite Typ in Word.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Word.
 rewrite Word. exact(TLBAccessedBits.TLBAccessedBits.fit_entry_good 121 _ Logic.eq_refl Good).
Qed.
Theorem zero {choices phase previous sample states}(view:edge_view choices phase previous sample states)sink:
 List.In(@Snode VarOrder.T sink(@Econst VarOrder.T(Fuint 121)(zeros 121)))(LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc sink(lane_store view)).
Proof.
 move=> Present.
 have[_ Word]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)sink _ (view_nodes view _ _ Present)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Word.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Word.
 rewrite Word. repeat apply(TLBAccessedBits.TLBAccessedBits.fit_entry_good 121 _ Logic.eq_refl).
 exact TLBAccessedBits.TLBAccessedBits.zero_entry.
Qed.
Print Assumptions reference.
Print Assumptions zero.
End ITLBMetadataLeaf.
