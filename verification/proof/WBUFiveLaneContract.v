From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 WBUFiveLaneBindings WBUFiveLaneCapture WBUFiveLaneSelection WBUControlFields
 ALUWritebackPipelineContracts.
Module WBUFiveLaneContract.



Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
(* Captured data only. This theorem neither identifies a legal instruction nor
   asserts a valid architectural writer or an ALU/LSU/MDU/CSR ISA effect. *)
Theorem captured_lane_to_next_wb_data choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) l :
 is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) = false ->
 Store.acc (7967%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before) = from_nat 3 (WBUFiveLaneBindings.WBUFiveLaneBindings.code l) ->
 Store.acc (8025%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (WBUFiveLaneBindings.WBUFiveLaneBindings.commit_port l) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Capture FU.
 have [FuCaptured _] := WBUControlFields.WBUControlFields.control_fields_two_views
 choices p0 p1 older i0 s0 i1 s1 before after Capture.
 have Selected : Store.acc (7879%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) = from_nat 3 (WBUFiveLaneBindings.WBUFiveLaneBindings.code l).
 { rewrite FuCaptured FU. destruct l; reflexivity. }
 have Data := WBUFiveLaneSelection.WBUFiveLaneSelection.selected_data after l Selected.
 have Carry := WBUFiveLaneCapture.WBUFiveLaneCapture.lane_two_views choices p0 p1 older i0 s0 i1 s1 before after l Capture.
 by rewrite Data Carry ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Definition commit_port (fu:nat) := WBUFiveLaneBindings.WBUFiveLaneBindings.commit_port (WBUFiveLaneBindings.WBUFiveLaneBindings.lane_of_nat fu).
Theorem captured_fu_to_next_wb_data choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) fu :
 fu < 5 ->
 is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) = false ->
 Store.acc (7967%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before) = from_nat 3 fu ->
 Store.acc (8025%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (commit_port fu) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Bound Capture FU.
 apply (captured_lane_to_next_wb_data choices p0 p1 older i0 s0 i1 s1
 before after (WBUFiveLaneBindings.WBUFiveLaneBindings.lane_of_nat fu) Capture).
 by rewrite (WBUFiveLaneBindings.WBUFiveLaneBindings.lane_of_nat_code fu Bound).
Qed.
Print Assumptions captured_lane_to_next_wb_data.
Print Assumptions captured_fu_to_next_wb_data.
End WBUFiveLaneContract.
