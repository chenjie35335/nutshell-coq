From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane X0ConnectionEquations
 NutCoreSegmentCertificates FastLoSegments ReferenceAddPathTypeMembers TypeFlowCertificates.
Definition busy_type_frontier : seq (VarOrder.T*fgtyp) := [::(45968%num,Fuint 32)].
Lemma busy_initial_register_initial : TE.vtyp (45968%num) (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) = Fuint 32.
Proof. vm_compute. reflexivity. Qed.
Lemma busy_initial_register_frame : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (45968%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem busy_types_in_view choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) busy_type_frontier.
Proof.
 constructor.
 - apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   + rewrite type_env_filter nut_segment_declarations_correct. exact busy_initial_register_initial.
   + exact busy_initial_register_frame.
 - constructor.
Qed.
Print Assumptions busy_types_in_view.
