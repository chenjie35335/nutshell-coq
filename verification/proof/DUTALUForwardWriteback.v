From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 OriginalX0Assertion DUTIssueCaptureProgress DUTALUForwardValue
 ALUWritebackPipelineContracts WBUControlFields WBUALUContract WBUValidCycle.
Module DUTALUForwardWriteback.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.
(* Payload equality only: reset and pipeline flush may invalidate the WB
   token independently of the enabled payload capture. *)
Theorem alu_forward_to_next_wb_data choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1) :
 R.eval_module choices p0 1 [::lo_module_0] (0%num) [::] older i0 false=Some s0 ->
 R.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false=Some s1 ->
 is_zero(Store.acc (8324%num)(L.lane_store v0))=false ->
 is_zero(Store.acc (8009%num)(L.lane_store v0))=false ->
 Store.acc (7967%num)(L.lane_store v0)=from_nat 3 0 ->
 is_zero(Store.acc (7951%num)(L.lane_store v0))=true ->
 Store.acc (8025%num)(L.lane_store v1)=Store.acc (8017%num)(L.lane_store v0).
Proof.
 move=> Run0 Run1 Issue Live FU ExFlush.
 have Capture:=ICP.issue_capture_with_live_ex_advances_wb choices p0 older i0 s0 v0 Issue Live.
 have Forward:=AFV.alu_forward_value_in_view choices p0 older i0 s0 v0 Live FU ExFlush.
 have [FuCaptured _]:=WBUControlFields.WBUControlFields.control_fields_two_views
 choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 have Selected:Store.acc (7879%num)(L.lane_store v1)=from_nat 3 0.
 { rewrite FuCaptured FU. reflexivity. }
 have [before [after [BeforeRoot [AfterRoot Carry]]]]:=P.pipe_two_real_cycles
 choices p0 p1 older i0 s0 i1 s1 Run0 Run1.
 rewrite (V.view_root v0) in BeforeRoot. have EqualBefore:=Some_inj BeforeRoot. subst before.
 rewrite (V.view_root v1) in AfterRoot. have EqualAfter:=Some_inj AfterRoot. subst after.
 have [wb [Root Data]]:=wbu_alu_successful_evaluation choices p1 s0 i1 false s1 Run1.
 rewrite (V.view_root v1) in Root. have EqualWB:=Some_inj Root. subst wb.
 rewrite (Data Selected) (Carry Capture) P.uint_fit_idempotent.
 exact (Logic.eq_sym Forward).
Qed.
Print Assumptions alu_forward_to_next_wb_data.

(* A valid WB token additionally needs reset disabled and WB flush disabled.
   These are separate from the EX flush required by the ALU forwarding mux. *)
Theorem alu_forward_to_next_valid_wb choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1) :
 R.eval_module choices p0 1 [::lo_module_0] (0%num) [::] older i0 false=Some s0 ->
 R.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false=Some s1 ->
 is_zero(Store.acc (8324%num)(L.lane_store v0))=false ->
 is_zero(Store.acc (8009%num)(L.lane_store v0))=false ->
 Store.acc (7967%num)(L.lane_store v0)=from_nat 3 0 ->
 is_zero(Store.acc (7951%num)(L.lane_store v0))=true ->
 is_zero(Store.acc (1297%num)(L.lane_store v0))=true ->
 is_zero(Store.acc (8320%num)(L.lane_store v0))=true ->
 Store.acc (8025%num)(L.lane_store v1)=Store.acc (8017%num)(L.lane_store v0) /\
 Store.acc (7921%num)(L.lane_store v1)=[::true].
Proof.
 move=> Run0 Run1 Issue Live FU ExFlush Reset WBFlush. split.
 - exact (alu_forward_to_next_wb_data choices p0 p1 older i0 s0 i1 s1 v0 v1 Run0 Run1 Issue Live FU ExFlush).
 - have Capture:=ICP.issue_capture_with_live_ex_advances_wb choices p0 older i0 s0 v0 Issue Live.
   exact (WBUValidCycle.WBUValidCycle.valid_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture Reset WBFlush).
Qed.
Print Assumptions alu_forward_to_next_valid_wb.
End DUTALUForwardWriteback.
