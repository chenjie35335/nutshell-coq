From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import MstatusBitProjection CSRDelegationReservedBitsMath LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits TLBEntryLogic ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetadataBits.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma zero_bit k:nth false(zeros 121)k=false.
Proof. unfold zeros. rewrite nth_nseq. by case:(k < 121). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Theorem union {choices phase previous sample states}(view:edge_view choices phase previous sample states)sink left right k:
 k < 121 ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)))(LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp left(view_types view)=Fuint 121 ->TE.vtyp right(view_types view)=Fuint 121 ->
 nth false(Store.acc sink(lane_store view))k=(nth false(Store.acc left(lane_store view))k || nth false(Store.acc right(lane_store view))k).
Proof.
 move=> Bound Present LeftType RightType.
 have[_ Word]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)sink _ (view_nodes view _ _ Present)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite LeftType RightType in Word.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Word.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite LeftType RightType in Word.
 rewrite Word(MstatusBitProjection.MstatusBitProjection.nth_fit_inside 121 _ k Bound).
 cbn[LoFirrtl.ebinop_op]. rewrite !zext0 CSRDelegationReservedBitsMath.CSRDelegationReservedBitsMath.nth_or. reflexivity.
Qed.
Theorem masked {choices phase previous sample states}(view:edge_view choices phase previous sample states)sink selector source k:
 k < 121 ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T selector)(@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint 1)[::false])))(LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp source(view_types view)=Fuint 121 ->
 nth false(Store.acc sink(lane_store view))k=(~~is_zero(Store.acc selector(lane_store view)) && nth false(Store.acc source(lane_store view))k).
Proof.
 move=> Bound Present Typ.
 have[_ Word]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)sink _ (view_nodes view _ _ Present)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite Typ in Word.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Word.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite Typ in Word.
 cbn[Nat.max Nat.sub]in Word. rewrite !zext0 in Word.
 rewrite Word(MstatusBitProjection.MstatusBitProjection.nth_fit_inside 121 _ k Bound).
 case:(is_zero(Store.acc selector(lane_store view))); last reflexivity.
 change(nth false(zeros 121)k=false). exact(zero_bit k).
Qed.
Print Assumptions union.
Print Assumptions masked.
End ITLBMetadataBits.
