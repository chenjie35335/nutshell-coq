From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import PipelineResetBindings NutCoreModel ActualFlatEdgeView
 ActualRegisterLane FastLoSegments NutCoreSegmentCertificates X0ConnectionEquations ParameterizedRFTransitionCone.
Module PipelineResetCoherence.




Lemma initial_1297 : TE.vtyp (1297%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_1297 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (1297%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_8144 : TE.vtyp (8144%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_8144 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8144%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_7922 : TE.vtyp (7922%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_7922 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (7922%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem pipeline_reset_equal choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc (7922%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have P0 : List.In lo_module_0_stmt_64559 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.PipelineResetBindings.PipelineResetBindings.control_equation_pending. by left. }
 have T1297 : TE.vtyp (1297%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_1297.
 - exact frame_1297. }
 have E1297 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (1297%num) (2%num) 1 P0 T1297.
 have P1 : List.In lo_module_0_stmt_56349 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.PipelineResetBindings.PipelineResetBindings.control_equation_pending. right. by left. }
 have T8144 : TE.vtyp (8144%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_8144.
 - exact frame_8144. }
 have E8144 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8144%num) (1297%num) 1 P1 T8144.
 have P2 : List.In lo_module_0_stmt_56554 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.PipelineResetBindings.PipelineResetBindings.control_equation_pending. right. right. by left. }
 have T7922 : TE.vtyp (7922%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_7922.
 - exact frame_7922. }
 have E7922 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (7922%num) (1297%num) 1 P2 T7922.
 rewrite E8144 E7922 E1297.
 by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions pipeline_reset_equal.
End PipelineResetCoherence.
