From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import PipelineFlushBindings NutCoreModel ActualFlatEdgeView
 ActualRegisterLane FastLoSegments NutCoreSegmentCertificates X0ConnectionEquations.
Module PipelineFlushCoherence.




Lemma initial_46599 : TE.vtyp (46599%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 4.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_46599 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (46599%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_1861 : TE.vtyp (1861%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 4.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_1861 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (1861%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_1072 : TE.vtyp (1072%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 2.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_1072 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (1072%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_8013 : TE.vtyp (8013%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_8013 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8013%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem pipeline_flush_equal choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (8320%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have P0 : List.In lo_module_0_stmt_9503 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.PipelineFlushBindings.PipelineFlushBindings.control_equation_pending. by left. }
 have P1 : List.In lo_module_0_stmt_9593 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.PipelineFlushBindings.PipelineFlushBindings.control_equation_pending. right. by left. }
 have P2 : List.In lo_module_0_stmt_15568 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.PipelineFlushBindings.PipelineFlushBindings.control_equation_pending. right. right. by left. }
 have P3 : List.In lo_module_0_stmt_63809 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.PipelineFlushBindings.PipelineFlushBindings.control_equation_pending. right. right. right. by left. }
 have P4 : List.In lo_module_0_stmt_64672 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.PipelineFlushBindings.PipelineFlushBindings.control_equation_pending. right. right. right. right. by left. }
 have P5 : List.In lo_module_0_stmt_56237 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.PipelineFlushBindings.PipelineFlushBindings.control_equation_pending. right. right. right. right. right. by left. }
 have P6 : List.In lo_module_0_stmt_56471 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.PipelineFlushBindings.PipelineFlushBindings.control_equation_pending. right. right. right. right. right. right. by left. }
 have P7 : List.In lo_module_0_stmt_55989 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.PipelineFlushBindings.PipelineFlushBindings.control_equation_pending. right. right. right. right. right. right. right. by left. }
 have P8 : List.In lo_module_0_stmt_56106 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.PipelineFlushBindings.PipelineFlushBindings.control_equation_pending. right. right. right. right. right. right. right. right. by left. }
 have T46599 : TE.vtyp (46599%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_46599.
 - exact frame_46599. }
 have T1861 : TE.vtyp (1861%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 4.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_1861.
 - exact frame_1861. }
 have T1072 : TE.vtyp (1072%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 2.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_1072.
 - exact frame_1072. }
 have T8013 : TE.vtyp (8013%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_8013.
 - exact frame_8013. }
 have [_ [word [Eval Node]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P0.
 change (Some (if ~~ is_zero (Store.acc (46584%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   then [::true;true;true;true] else [::false;false;false;false]) = Some word) in Eval.
 have Equal := Some_inj Eval. subst word.
 change (Store.acc (51585%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 4)
   (if ~~ is_zero (Store.acc (46584%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   then [::true;true;true;true] else [::false;false;false;false])) in Node.
 have E46599 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46599%num) (51585%num) 4 P1 T46599.
 have E1861 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (1861%num) (46599%num) 4 P2 T1861.
 have E1072 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (1072%num) (1071%num) 2 P4 T1072.
 have E8013 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8013%num) (8012%num) 1 P6 T8013.
 have [_ [w1071 [Eval1071 E1071]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P3.
 change (Some (extract 3 2 (Store.acc (1861%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w1071) in Eval1071.
 have Equal1071 := Some_inj Eval1071. subst w1071.
 change (Store.acc (1071%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 2) (extract 3 2 (Store.acc (1861%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in E1071.
 have [_ [w8012 [Eval8012 E8012]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P5.
 change (Some (extract 0 0 (Store.acc (1072%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w8012) in Eval8012.
 have Equal8012 := Some_inj Eval8012. subst w8012.
 change (Store.acc (8012%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (1072%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in E8012.
 have [_ [w8381 [Eval8381 E8381]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P7.
 change (Some (extract 0 0 (Store.acc (1072%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w8381) in Eval8381.
 have Equal8381 := Some_inj Eval8381. subst w8381.
 change (Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (1072%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in E8381.
 have [_ [w8320 [Eval8320 E8320]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P8.
 change (Some (extract 1 1 (Store.acc (1072%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = Some w8320) in Eval8320.
 have Equal8320 := Some_inj Eval8320. subst w8320.
 change (Store.acc (8320%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 1 1 (Store.acc (1072%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in E8320.
 rewrite E8013 E8012 E8381 E8320 E1072 E1071 E1861 E46599 Node.
 by case: (is_zero (Store.acc (46584%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Print Assumptions pipeline_flush_equal.
End PipelineFlushCoherence.
