From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations TypeFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution PCRegisterCapture WBUPCBindings.
Definition wbu_pc_type_frontier : seq (VarOrder.T*fgtyp) := [::(7564%num,Fuint 39);(8916%num,Fuint 39)].
Lemma pc_7564_initial : TE.vtyp (7564%num) (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) = Fuint 39.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_7564_frame : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (7564%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_8316_initial : TE.vtyp (8916%num) (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) = Fuint 39.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_8316_frame : all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8916%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem wbu_pc_types_in_view choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.view_types view) wbu_pc_type_frontier.
Proof.
 constructor.
 - apply (ActualRegisterLane.lane_type_from_frame view).
   + exact pc_7564_initial.
   + exact pc_7564_frame.
 - constructor.
   + apply (ActualRegisterLane.lane_type_from_frame view).
     * exact pc_8316_initial.
     * exact pc_8316_frame.
   + constructor.
Qed.
Print Assumptions wbu_pc_types_in_view.
