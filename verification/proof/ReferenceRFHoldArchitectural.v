From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ReferenceRFHoldCycles ReferenceADDInstructionView ReferenceFetchBypass.
Module RH := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem reference_add_mmode_x2_x3_hold choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:RH.edge_view choices p0 older i0 s0)
 (v1:RH.edge_view choices p1 s0 i1 s1)
 (v2:RH.edge_view choices p2 s1 i2 s2) :
 Store.acc (9773%num) (RH.C.current_values (RH.view_state v1)) = from_nat 32 3211443 ->
 Store.acc (9772%num) (RH.C.current_values (RH.view_state v1)) = [::true] ->
 Store.acc (9626%num) (RH.C.current_values (RH.view_state v1)) = [::true;true] ->
 is_zero (Store.acc (8902%num) (RH.C.current_values (RH.view_state v1))) = true ->
 Store.acc (9759%num) (RH.C.current_values (RH.view_state v2)) =
 Store.acc (9759%num) (RH.C.current_values (RH.view_state v1)) /\
 Store.acc (9757%num) (RH.C.current_values (RH.view_state v2)) =
 Store.acc (9757%num) (RH.C.current_values (RH.view_state v1)).
Proof.
 move=> Input Valid Privilege Reset.
 have [_ Accept] := reference_fetch_mmode_value_in_view choices p1 s0 i1 s1 v1 Privilege.
 have Instruction := reference_add_instruction_in_view choices p1 s0 i1 s1 v1 Input Valid Accept.
 exact (reference_add_x2_x3_hold_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2 Instruction Valid Reset).
Qed.
Print Assumptions reference_add_mmode_x2_x3_hold.
