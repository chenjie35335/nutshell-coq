From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane X0ConnectionEquations
 NutCoreSegmentCertificates FastLoSegments ReferenceAddPathTypeMembers TypeFlowCertificates.
Definition issue_branch_index_type_frontier : seq (VarOrder.T*fgtyp) := [::(7610%num,Fuint 4);(8344%num,Fuint 4)].
Lemma bridx_7610_initial : TE.vtyp (7610%num) (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 4.
Proof. vm_compute. reflexivity. Qed.
Lemma bridx_7610_frame : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (7610%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bridx_8344_initial : TE.vtyp (8344%num) (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 4.
Proof. vm_compute. reflexivity. Qed.
Lemma bridx_8344_frame : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8344%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem issue_branch_index_types_in_view choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) issue_branch_index_type_frontier.
Proof.
 constructor.
 - apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   + rewrite type_env_filter nut_segment_declarations_correct. exact bridx_7610_initial.
   + exact bridx_7610_frame.
 - constructor.
   + apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
     * rewrite type_env_filter nut_segment_declarations_correct. exact bridx_8344_initial.
     * exact bridx_8344_frame.
   + constructor.
Qed.
Print Assumptions issue_branch_index_types_in_view.
