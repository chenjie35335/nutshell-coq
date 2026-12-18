From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution MemoryReportFlagBits MemoryReportFlagTypes.
Module MemoryRequestZero.
Export SharedCircuitAliases.ExportCircuit.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Z := MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module B := MemoryReportFlagBits.MemoryReportFlagBits.
Module T := MemoryReportFlagTypes.MemoryReportFlagTypes.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Lemma node {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) sink rhs :
 List.In (@Snode VarOrder.T sink (@Eprim_binop VarOrder.T Band
 (@Eref VarOrder.T 105%num) (@Eref VarOrder.T rhs))) (C.pending lo_module_0_stmts) ->
 is_zero (Store.acc 105%num (lane_store view)) = true ->
 is_zero (Store.acc sink (lane_store view)) = true.
Proof.
 move=> Member NoRequest.
 have [_ Word] := P.node_legacy choices phase [::] (view_types view) (lane_store view) sink
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 105%num) (@Eref VarOrder.T rhs))
 (view_nodes view _ _ Member) Logic.eq_refl.
 rewrite Word. apply Z.zero_fit.
 rewrite LoExpressionFacts.value_binary !P.value_ref.
 apply Z.zero_band_left. exact NoRequest.
Qed.
Theorem requests {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 is_zero (Store.acc 105%num (lane_store view)) = true ->
 is_zero (Store.acc 1835%num (lane_store view)) = true /\
 is_zero (Store.acc 1852%num (lane_store view)) = true.
Proof.
 move=> NoRequest. split.
 - exact (node view 1835%num 1846%num
   (snode_is_pending _ _ _ (T.member _ (B.selected B.RequestRead))) NoRequest).
 - exact (node view 1852%num 1860%num
   (snode_is_pending _ _ _ (T.member _ (B.selected B.RequestWrite))) NoRequest).
Qed.
Print Assumptions requests.
End MemoryRequestZero.
