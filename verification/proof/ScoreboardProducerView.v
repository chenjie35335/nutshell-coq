From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ScoreboardProducerBindings NutCoreModel ActualFlatEdgeView
 ActualRegisterLane FastLoSegments NutCoreSegmentCertificates X0ConnectionEquations ParameterizedRFTransitionCone.
Module ScoreboardProducerView.




Lemma initial_8022 : TE.vtyp (8022%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_8022 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8022%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_8020 : TE.vtyp (8020%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_8020 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8020%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_8018 : TE.vtyp (8018%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 5.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_8018 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8018%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_8023 : TE.vtyp (8023%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_8023 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8023%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_8021 : TE.vtyp (8021%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_8021 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8021%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_8019 : TE.vtyp (8019%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 5.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_8019 : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8019%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem ex_producer_aliases choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8023%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (8009%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc (8021%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7963%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc (8019%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (7962%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have P0 : List.In lo_module_0_stmt_21829 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.ScoreboardProducerBindings.ScoreboardProducerBindings.control_equation_pending. by left. }
 have T8022 : TE.vtyp (8022%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_8022.
 - exact frame_8022. }
 have E8022 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8022%num) (8009%num) 1 P0 T8022.
 have P1 : List.In lo_module_0_stmt_21830 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.ScoreboardProducerBindings.ScoreboardProducerBindings.control_equation_pending. right. by left. }
 have T8020 : TE.vtyp (8020%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_8020.
 - exact frame_8020. }
 have E8020 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8020%num) (7963%num) 1 P1 T8020.
 have P2 : List.In lo_module_0_stmt_21831 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.ScoreboardProducerBindings.ScoreboardProducerBindings.control_equation_pending. right. right. by left. }
 have T8018 : TE.vtyp (8018%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_8018.
 - exact frame_8018. }
 have E8018 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8018%num) (7962%num) 5 P2 T8018.
 have P3 : List.In lo_module_0_stmt_56466 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.ScoreboardProducerBindings.ScoreboardProducerBindings.control_equation_pending. right. right. right. by left. }
 have T8023 : TE.vtyp (8023%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_8023.
 - exact frame_8023. }
 have E8023 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8023%num) (8022%num) 1 P3 T8023.
 have P4 : List.In lo_module_0_stmt_56467 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.ScoreboardProducerBindings.ScoreboardProducerBindings.control_equation_pending. right. right. right. right. by left. }
 have T8021 : TE.vtyp (8021%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_8021.
 - exact frame_8021. }
 have E8021 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8021%num) (8020%num) 1 P4 T8021.
 have P5 : List.In lo_module_0_stmt_56468 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.ScoreboardProducerBindings.ScoreboardProducerBindings.control_equation_pending. right. right. right. right. right. by left. }
 have T8019 : TE.vtyp (8019%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5.
 {apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact initial_8019.
 - exact frame_8019. }
 have E8019 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8019%num) (8018%num) 5 P5 T8019.
 rewrite E8023 E8021 E8019 E8022 E8020 E8018.
 by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions ex_producer_aliases.
End ScoreboardProducerView.
