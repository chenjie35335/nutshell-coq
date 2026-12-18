From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel TLBExecution CSRPortIFUCachePulse
 CSRPortIFUCacheMarks CSRPortIFUCacheStateRegister.
Module CSRPortIFUCacheBridge.
Export SharedCircuitAliases.ExportCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUCachePulse.CSRPortIFUCachePulse.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Lemma initial choices init start:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 exists st, C.state_at [::] start=Some st /\
 sane (C.next_registers st) /\ active (C.next_registers st)=false.
Proof.
 move=> Init. have [st [Root [_ State]]]:=CSRPortIFUCacheStateRegister.CSRPortIFUCacheStateRegister.initialized _ _ _ Init.
 exists st. split; first exact Root.
 rewrite /sane /active /occupied State. by split.
Qed.
Lemma link {choices phase previous sample states} (v:edge_view choices phase previous sample states) st:
 C.state_at [::] previous=Some st ->
 (sane (C.next_registers st) -> sane (lane_store v)) /\
 active (lane_store v)=active (C.next_registers st).
Proof.
 move=> Root.
 have A:=CSRPortIFUCacheStateRegister.CSRPortIFUCacheStateRegister.current_carry v _ Root.
 have B:=CSRPortIFUCacheMarks.CSRPortIFUCacheMarks.carry v CSRPortIFUCacheMarks.CSRPortIFUCacheMarks.First _ Root.
 have D:=CSRPortIFUCacheMarks.CSRPortIFUCacheMarks.carry v CSRPortIFUCacheMarks.CSRPortIFUCacheMarks.Second _ Root.
 unfold CSRPortIFUCacheMarks.CSRPortIFUCacheMarks.reg in B,D.
 by rewrite /sane /active /occupied /kill /seen A B D;split.
Qed.
Print Assumptions link.
End CSRPortIFUCacheBridge.
