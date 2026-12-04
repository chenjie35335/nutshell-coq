From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane X0ConnectionEquations
 NutCoreSegmentCertificates FastLoSegments ReferenceAddPathTypeMembers TypeFlowCertificates.
Definition issue_pc_type_frontier : seq (VarOrder.T*fgtyp) := [::(7676%num,Fuint 39);(8377%num,Fuint 39)].
Lemma pc_7676_initial : TE.vtyp (7676%num) (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 39.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_7676_frame : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (7676%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_8377_initial : TE.vtyp (8377%num) (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 39.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_8377_frame : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8377%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem issue_pc_types_in_view choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) issue_pc_type_frontier.
Proof.
 constructor.
 - apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   + rewrite type_env_filter nut_segment_declarations_correct. exact pc_7676_initial.
   + exact pc_7676_frame.
 - constructor.
   + apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
     * rewrite type_env_filter nut_segment_declarations_correct. exact pc_8377_initial.
     * exact pc_8377_frame.
   + constructor.
Qed.
Print Assumptions issue_pc_types_in_view.
