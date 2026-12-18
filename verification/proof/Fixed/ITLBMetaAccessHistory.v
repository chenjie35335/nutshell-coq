From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import MstatusBitProjection LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaFlagAccess ITLBMetaFlagTypes ITLBMetaAccessStep ITLBMetaFlagRegister ITLBMetaEnableRegister ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetaAccessHistory.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem prefix choices init start xs :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 forall previous, ProtocolRun.execute choices start xs previous ->
 exists old, LoCircuit.LoCircuit.state_at [::] previous=Some old /\
 (is_zero(Store.acc 5967%num(LoCircuit.LoCircuit.next_registers old))=false ->
 nth false(Store.acc 5955%num(LoCircuit.LoCircuit.next_registers old))6=true).
Proof.
 move=> Init. elim/last_ind:xs=>[|xs sample IH] previous Trace.
 - have[old[Root[_ Zero]]]:=ITLBMetaEnableRegister.ITLBMetaEnableRegister.initialized choices init start Init.
   change(Some start=Some previous)in Trace. injection Trace as Same. subst previous.
   exists old. split; first exact Root. rewrite Zero. discriminate.
 - have[before[Earlier Eval]]:=ProtocolRun.split_last choices start xs sample previous Trace.
   have[view _]:=successful_edge_view _ _ _ _ _ Eval.
   exists(view_state view). split; first exact(view_root view).
   exact(ITLBMetaAccessStep.ITLBMetaAccessStep.next choices init start xs _ _ _ _ view Init Earlier).
Qed.
Theorem current choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero(Store.acc 5967%num(lane_store view))=false ->
 nth false(Store.acc 5955%num(lane_store view))6=true.
Proof.
 move=> Init Trace.
 have[old[Root Good]]:=prefix choices init start xs Init previous Trace.
 rewrite(ITLBMetaEnableRegister.ITLBMetaEnableRegister.current_carry view old Root)
 (ITLBMetaFlagRegister.ITLBMetaFlagRegister.current_carry view old Root).
 exact Good.
Qed.
Print Assumptions current.
End ITLBMetaAccessHistory.
