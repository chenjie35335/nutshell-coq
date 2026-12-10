From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane MscratchRegisterStep MscratchUpdateTypesOptimized.
Module MscratchActualStep.
Lemma reset {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (41544%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (41899%num) (LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 64) [:: false].
Proof.
 exact (NutProof.MscratchRegisterStep.MscratchRegisterStep.mscratch_dut_reset view
 (NutProof.MscratchUpdateTypesOptimized.MscratchUpdateTypesOptimized.update_type view)).
Qed.
Lemma no_reset {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (41544%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 Store.acc (41899%num) (LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41981%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 exact (NutProof.MscratchRegisterStep.MscratchRegisterStep.mscratch_dut_no_reset view
 (NutProof.MscratchUpdateTypesOptimized.MscratchUpdateTypesOptimized.update_type view)).
Qed.
Print Assumptions reset.
Print Assumptions no_reset.
End MscratchActualStep.
