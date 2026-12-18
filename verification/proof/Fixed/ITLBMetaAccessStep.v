From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import MstatusBitProjection LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaFlagAccess ITLBMetaFlagTypes ITLBMetaFlagRegister ITLBMetaEnableRegister ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetaAccessStep.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma fit_live word : is_zero(LoCircuit.LoCircuit.fit(Fuint 1)word)=false -> is_zero word=false.
Proof.
 destruct word as [|[] tail]; unfold LoCircuit.LoCircuit.fit,zext; simpl; rewrite ?take0; simpl; intros H; try discriminate; reflexivity.
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Theorem next choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero(Store.acc 5967%num(LoCircuit.LoCircuit.next_registers(view_state view)))=false ->
 nth false(Store.acc 5955%num(LoCircuit.LoCircuit.next_registers(view_state view)))6=true.
Proof.
 move=> Init Trace Live.
 have[EnableType FlagType]:=ITLBMetaFlagTypes.ITLBMetaFlagTypes.actual view.
 have Enable:=ITLBMetaEnableRegister.ITLBMetaEnableRegister.next_value view EnableType.
 have Flag:=ITLBMetaFlagRegister.ITLBMetaFlagRegister.next_value view FlagType.
 rewrite Enable in Live.
 case Reset:(is_zero(Store.acc 5766%num(lane_store view)))in Live; last discriminate Live.
 have InputLive:=fit_live _ Live.
 rewrite Flag (MstatusBitProjection.MstatusBitProjection.nth_fit_inside 8 _ 6 Logic.eq_refl).
 exact(ITLBMetaFlagAccess.ITLBMetaFlagAccess.accessed choices init start xs phase previous sample states view Init Trace InputLive).
Qed.
Print Assumptions next.
End ITLBMetaAccessStep.
