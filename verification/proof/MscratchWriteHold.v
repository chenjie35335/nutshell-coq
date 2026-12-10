From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane MscratchActualStep MscratchActualUpdate ParameterizedRFTransitionCone.
Module MscratchWriteHold.
Lemma write {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (41544%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 is_zero (Store.acc (43834%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (41899%num) (LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (43833%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Reset Write.
 rewrite (NutProof.MscratchActualStep.MscratchActualStep.no_reset view Reset)
 (NutProof.MscratchActualUpdate.MscratchActualUpdate.update_selection view) Write.
 exact (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Lemma hold {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (41544%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 is_zero (Store.acc (43834%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 Store.acc (41899%num) (LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41899%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Reset Hold.
 rewrite (NutProof.MscratchActualStep.MscratchActualStep.no_reset view Reset)
 (NutProof.MscratchActualUpdate.MscratchActualUpdate.update_selection view) Hold.
 exact (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Print Assumptions write.
Print Assumptions hold.
End MscratchWriteHold.
