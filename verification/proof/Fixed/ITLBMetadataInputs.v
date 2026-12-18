From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits ITLBMetadataReadRegisters ITLBMetadataNext ITLBMetadataTypes ITLBMetadataMux ITLBMetadataGuardedMux ITLBMetadataLeaf ITLBMetadataData ITLBMetadataReadStep ITLBMetadataReadHistory ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetadataInputs.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition inputid(hi lo:bool):VarOrder.T:=if hi then(if lo then 5753%num else 5754%num)else(if lo then 5755%num else 5756%num).
Definition position(hi lo:bool):nat:=if hi then(if lo then 96776 else 96775)else(if lo then 96774 else 96773).
Lemma link hi lo:chain S.table S.base regs 121(inputid hi lo)(ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.id hi lo)[::position hi lo].
Proof. destruct hi,lo; vm_compute; repeat split; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem good hi lo choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc(inputid hi lo)(lane_store view)).
Proof.
 move=> Init Trace. rewrite(path_value(ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)121 _ _ _ (link hi lo)).
 apply(TLBAccessedBits.TLBAccessedBits.fit_entry_good 121 _ Logic.eq_refl).
 exact(ITLBMetadataReadHistory.ITLBMetadataReadHistory.current hi lo choices init start xs phase previous sample states view Init Trace).
Qed.
Print Assumptions good.
End ITLBMetadataInputs.
