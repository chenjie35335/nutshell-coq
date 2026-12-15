From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 WBUFiveLaneBindings ALUWritebackPipelineContracts.
Module WBUFiveLaneCapture.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.fields -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = typ.
Proof.
 move=> Member. apply NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame.
 - apply/eqP. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.initial_types Member).
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.type_frames Member).
Qed.
Theorem capture_lane {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) l :
 is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.reg l) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.commit_port l) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Capture.
 exact (NutProof.ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.reg l) 64 (1298%num) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.capture_node l)
 (8256%num) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.commit_port l) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.decl_prefix l) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.decl_suffix l) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.drive_prefix l) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.drive_suffix l)
 (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.decl_split l) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.drive_split l) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.reg_member l) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.decl_before l) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.decl_after l) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.drive_after l)
 (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.capture_pending l) (field_type view _ _ (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.reg_field l)) (field_type view _ _ (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.commit_field l)) Capture).
Qed.
Theorem lane_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) l :
 is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) = false ->
 Store.acc (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.reg l) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.commit_port l) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Capture.
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.reg l) 64 (1298%num)
 (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.decl_prefix l) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.decl_suffix l) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.decl_split l) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.decl_after l) (NutProof.WBUFiveLaneBindings.WBUFiveLaneBindings.pending_frame l).
 rewrite Carry. exact (capture_lane before l Capture).
Qed.
Print Assumptions field_type.
Print Assumptions capture_lane.
Print Assumptions lane_two_views.
End WBUFiveLaneCapture.
