From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits TLBFlagLogic ITLBHitSelection ITLBHitLaneValid ITLBMetadataBits TLBHitBoolMath ITLBHitMetadata ITLBMetadataLeaf ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBHitMetadataValid.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem valid {choices phase previous sample states}(view:edge_view choices phase previous sample states):
 is_zero(Store.acc 6638%num(lane_store view))=false ->nth false(Store.acc 7052%num(lane_store view))52=true.
Proof.
 move=> Hit. have[b0[b1[b2[b3[B0[B1[B2[B3[Any[S0[S1[S2 S3]]]]]]]]]]]]:=ITLBHitSelection.ITLBHitSelection.controls view Hit.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have T5756:=wire Snap 5756%num 121 ITLBHitMetadata.ITLBHitMetadata.wire_5756.
 have T5755:=wire Snap 5755%num 121 ITLBHitMetadata.ITLBHitMetadata.wire_5755.
 have T5754:=wire Snap 5754%num 121 ITLBHitMetadata.ITLBHitMetadata.wire_5754.
 have T5753:=wire Snap 5753%num 121 ITLBHitMetadata.ITLBHitMetadata.wire_5753.
 have T7058:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7058%num(Fuint 121)ITLBHitMetadata.ITLBHitMetadata.type_7058.
 have T7057:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7057%num(Fuint 121)ITLBHitMetadata.ITLBHitMetadata.type_7057.
 have T7055:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7055%num(Fuint 121)ITLBHitMetadata.ITLBHitMetadata.type_7055.
 have T7053:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7053%num(Fuint 121)ITLBHitMetadata.ITLBHitMetadata.type_7053.
 have T7056:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7056%num(Fuint 121)ITLBHitMetadata.ITLBHitMetadata.type_7056.
 have T7054:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7054%num(Fuint 121)ITLBHitMetadata.ITLBHitMetadata.type_7054.
 have E7058:=ITLBMetadataBits.ITLBMetadataBits.masked view 7058%num 7062%num 5756%num 52 Logic.eq_refl(snode_is_pending _ _ _ ITLBHitMetadata.ITLBHitMetadata.P0)T5756.
 have E7057:=ITLBMetadataBits.ITLBMetadataBits.masked view 7057%num 7061%num 5755%num 52 Logic.eq_refl(snode_is_pending _ _ _ ITLBHitMetadata.ITLBHitMetadata.P1)T5755.
 have E7055:=ITLBMetadataBits.ITLBMetadataBits.masked view 7055%num 7060%num 5754%num 52 Logic.eq_refl(snode_is_pending _ _ _ ITLBHitMetadata.ITLBHitMetadata.P2)T5754.
 have E7053:=ITLBMetadataBits.ITLBMetadataBits.masked view 7053%num 7059%num 5753%num 52 Logic.eq_refl(snode_is_pending _ _ _ ITLBHitMetadata.ITLBHitMetadata.P3)T5753.
 have E7056:=ITLBMetadataBits.ITLBMetadataBits.union view 7056%num 7058%num 7057%num 52 Logic.eq_refl(snode_is_pending _ _ _ ITLBHitMetadata.ITLBHitMetadata.P4)T7058 T7057.
 have E7054:=ITLBMetadataBits.ITLBMetadataBits.union view 7054%num 7056%num 7055%num 52 Logic.eq_refl(snode_is_pending _ _ _ ITLBHitMetadata.ITLBHitMetadata.P5)T7056 T7055.
 have E7052:=ITLBMetadataBits.ITLBMetadataBits.union view 7052%num 7054%num 7053%num 52 Logic.eq_refl(snode_is_pending _ _ _ ITLBHitMetadata.ITLBHitMetadata.P6)T7054 T7053.
 rewrite E7052 E7054 E7056 E7058 E7057 E7055 E7053 S0 S1 S2 S3 !TLBHitBoolMath.TLBHitBoolMath.bit_live.
 apply(TLBHitBoolMath.TLBHitBoolMath.selected_valid b0 b1 b2 b3 _ _ _ _ Any).
 - move=> On. apply(ITLBHitLaneValid.ITLBHitLaneValid.valid false false view). rewrite B0 On. reflexivity.
 - move=> On. apply(ITLBHitLaneValid.ITLBHitLaneValid.valid false true view). rewrite B1 On. reflexivity.
 - move=> On. apply(ITLBHitLaneValid.ITLBHitLaneValid.valid true false view). rewrite B2 On. reflexivity.
 - move=> On. apply(ITLBHitLaneValid.ITLBHitLaneValid.valid true true view). rewrite B3 On. reflexivity.
Qed.
Print Assumptions valid.
End ITLBHitMetadataValid.
