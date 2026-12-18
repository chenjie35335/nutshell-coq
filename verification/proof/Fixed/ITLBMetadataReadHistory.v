From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits ITLBMetadataReadRegisters ITLBMetadataNext ITLBMetadataTypes ITLBMetadataMux ITLBMetadataGuardedMux ITLBMetadataLeaf ITLBMetadataData ITLBMetadataReadStep ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetadataReadHistory.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem prefix hi lo choices init start xs:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 forall previous,ProtocolRun.execute choices start xs previous ->
 exists old,LoCircuit.LoCircuit.state_at [::]previous=Some old /\
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc(ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.id hi lo)(LoCircuit.LoCircuit.next_registers old)).
Proof.
 move=> Init. elim/last_ind:xs=>[|xs sample IH]previous Trace.
 - have[old[Root[_ Zero]]]:=ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.initialized hi lo choices init start Init.
   change(Some start=Some previous)in Trace. injection Trace as Same. subst previous.
   exists old. split; first exact Root. rewrite Zero. exact TLBAccessedBits.TLBAccessedBits.zero_entry.
 - have[before[Earlier Eval]]:=ProtocolRun.split_last choices start xs sample previous Trace.
   have[view _]:=successful_edge_view _ _ _ _ _ Eval.
   have[old[Root Good]]:=IH before Earlier.
   have Carry:=ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.carry hi lo view old Root.
   have Current:TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc(ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.id hi lo)(lane_store view)).
   { rewrite Carry. exact Good. }
   exists(view_state view). split; first exact(view_root view).
   exact(ITLBMetadataReadStep.ITLBMetadataReadStep.preserves hi lo choices init start xs _ _ _ _ view Init Earlier Current).
Qed.
Theorem current hi lo choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc(ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.id hi lo)(lane_store view)).
Proof.
 move=> Init Trace. have[old[Root Good]]:=prefix hi lo choices init start xs Init previous Trace.
 rewrite(ITLBMetadataReadRegisters.ITLBMetadataReadRegisters.carry hi lo view old Root). exact Good.
Qed.
Print Assumptions current.
End ITLBMetadataReadHistory.
