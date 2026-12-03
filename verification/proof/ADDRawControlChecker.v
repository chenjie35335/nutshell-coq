From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView ActualRegisterLane
 ADDAlignedChecker ADDCommitObservation DUTAddMaskedWriteEnable.
Module OB := ActualFlatEdgeView.ActualFlatEdgeView.
Module OBL := ActualRegisterLane.ActualRegisterLane.
Theorem add_three_views_raw_control_checker choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:OB.edge_view choices p0 older i0 s0)
 (v1:OB.edge_view choices p1 s0 i1 s1)
 (v2:OB.edge_view choices p2 s1 i2 s2) :
 OX_R.eval_module choices p0 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 OX_R.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 OX_R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 Store.acc (7678%num) (OBL.lane_store v0) = from_nat 64 3211443 ->
 Store.acc (41617%num) (OBL.lane_store v0) = from_nat 7 64 ->
 is_zero (Store.acc (8256%num) (OBL.lane_store v0)) = false ->
 is_zero (Store.acc (1297%num) (OBL.lane_store v0)) = true ->
 is_zero (Store.acc (8320%num) (OBL.lane_store v0)) = true ->
 Store.acc (7967%num) (OBL.lane_store v0) = from_nat 3 0 ->
 Store.acc (7962%num) (OBL.lane_store v0) = from_nat 5 1 ->
 Store.acc (7963%num) (OBL.lane_store v0) = [::true] ->
 is_zero (Store.acc (8144%num) (OBL.lane_store v1)) = true ->
 is_zero (Store.acc (7922%num) (OBL.lane_store v1)) = true ->
 Store.acc (9626%num) (OBL.lane_store v2) = [::true;true] ->
 to_Zpos (Store.acc (41619%num) (OBL.lane_store v0)) = to_Zpos (Store.acc (9759%num) (OBL.lane_store v2)) ->
 to_Zpos (Store.acc (41618%num) (OBL.lane_store v0)) = to_Zpos (Store.acc (9757%num) (OBL.lane_store v2)) ->
 Store.acc (8768%num) (OBL.lane_store v2) = [::true].
Proof.
 move=> Run0 Run1 Run2 Instruction Add Capture Reset0 Flush FU Dest RawWen ResetRF ResetCommit Privilege Left Right.
 have Wen := dut_add_masked_wen_from_control choices p0 older i0 s0 v0 RawWen FU.
 have [RefInstruction RefValid] := add_three_views_reference_observation choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2 Instruction Capture Reset0 Flush ResetCommit.
 have [before [after [BeforeRoot [AfterRoot Result]]]] :=
 add_aligned_three_cycles_predicate choices p0 p1 older i0 s0 i1 s1 p2 i2 s2 v2 Run0 Run1 Run2.
 rewrite (OB.view_root v0) in BeforeRoot. have EqualBefore := Some_inj BeforeRoot. subst before.
 rewrite (OB.view_root v1) in AfterRoot. have EqualAfter := Some_inj AfterRoot. subst after.
 exact (Result Add Capture Reset0 Flush FU Dest Wen ResetRF RefInstruction RefValid Privilege Left Right).
Qed.
Print Assumptions add_three_views_raw_control_checker.
