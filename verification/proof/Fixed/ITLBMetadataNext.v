From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits ITLBMetadataRegisters ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetadataNext.
Import ActualFlatEdgeView ActualRegisterLane.
Definition zeroid(hi lo:bool):VarOrder.T:=if hi then(if lo then 5883%num else 5886%num)else(if lo then 5889%num else 5892%num).
Definition nextid(hi lo:bool):VarOrder.T:=if hi then(if lo then 5882%num else 5885%num)else(if lo then 5888%num else 5891%num).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Theorem good hi lo {choices phase previous sample states}(view:edge_view choices phase previous sample states):
 TE.vtyp(zeroid hi lo)(view_types view)=Fuint 121 ->
 TE.vtyp(nextid hi lo)(view_types view)=Fuint 121 ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc(zeroid hi lo)(lane_store view)) ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc(nextid hi lo)(lane_store view)) ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc(ITLBMetadataRegisters.ITLBMetadataRegisters.id hi lo)(LoCircuit.LoCircuit.next_registers(view_state view))).
Proof.
 move=> ZeroType NextType ZeroGood NextGood.
 have[word[Value Saved]]:=ITLBMetadataRegisters.ITLBMetadataRegisters.next_driver hi lo view.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(ITLBMetadataRegisters.ITLBMetadataRegisters.body hi lo)choices phase[::]_ (lane_store view)(view_types view)Logic.eq_refl)in Value.
 unfold ITLBMetadataRegisters.ITLBMetadataRegisters.body in Value.
 fold(zeroid hi lo)(nextid hi lo)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite ZeroType NextType in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite !zext0 in Value.
 injection Value as Eq. rewrite Saved -Eq.
 case:(is_zero(Store.acc 5729%num(lane_store view))); repeat apply(TLBAccessedBits.TLBAccessedBits.fit_entry_good 121 _ Logic.eq_refl); assumption.
Qed.
Print Assumptions good.
End ITLBMetadataNext.
