From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 WBUFiveLaneBindings ALUWritebackPipelineContracts.
Module WBUFiveLaneCapture.
Module A := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module B := WBUFiveLaneBindings.WBUFiveLaneBindings.
Module C := LoCircuit.LoCircuit.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states}
 (view:A.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) B.fields -> TE.vtyp id (A.view_types view) = typ.
Proof.
 move=> Member. apply L.lane_type_from_frame.
 - apply/eqP. exact (N.all_list_member _ _ _ _ B.initial_types Member).
 - exact (N.all_list_member _ _ _ _ B.type_frames Member).
Qed.
Theorem capture_lane {choices phase previous inputs states}
 (view:A.edge_view choices phase previous inputs states) l :
 is_zero (Store.acc (8256%num) (L.lane_store view)) = false ->
 Store.acc (B.reg l) (C.next_registers (A.view_state view)) =
 C.fit (Fuint 64) (Store.acc (B.commit_port l) (L.lane_store view)).
Proof.
 move=> Capture.
 exact (L.lane_enabled_capture view (B.reg l) 64 (1298%num) (B.capture_node l)
 (8256%num) (B.commit_port l) (B.decl_prefix l) (B.decl_suffix l) (B.drive_prefix l) (B.drive_suffix l)
 (B.decl_split l) (B.drive_split l) (B.reg_member l) (B.decl_before l) (B.decl_after l) (B.drive_after l)
 (B.capture_pending l) (field_type view _ _ (B.reg_field l)) (field_type view _ _ (B.commit_field l)) Capture).
Qed.
Theorem lane_two_views choices p0 p1 older i0 s0 i1 s1
 (before:A.edge_view choices p0 older i0 s0)
 (after:A.edge_view choices p1 s0 i1 s1) l :
 is_zero (Store.acc (8256%num) (L.lane_store before)) = false ->
 Store.acc (B.reg l) (L.lane_store after) =
 C.fit (Fuint 64) (Store.acc (B.commit_port l) (L.lane_store before)).
Proof.
 move=> Capture.
 have Carry := L.lane_current_carry after (B.reg l) 64 (1298%num)
 (B.decl_prefix l) (B.decl_suffix l) (A.view_state before) (A.view_root before)
 (B.decl_split l) (B.decl_after l) (B.pending_frame l).
 rewrite Carry. exact (capture_lane before l Capture).
Qed.
Print Assumptions field_type.
Print Assumptions capture_lane.
Print Assumptions lane_two_views.
End WBUFiveLaneCapture.
