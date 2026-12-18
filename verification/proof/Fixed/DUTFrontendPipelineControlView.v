From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import UpdatedStatic TLBExecution DUTFrontendPipelineControl FrontendPCBindings.
Import FrontendPCBindings.FrontendPCBindings.
Module DUTFrontendPipelineControlView.
Module OX_C := LoCircuit.LoCircuit.
Definition positions := iota 14861 5.
Definition source_at position := nth (@Sskip VarOrder.T) lo_module_0_stmts position.
Lemma rows : DUTFrontendPipelineControl.DUTFrontendPipelineControl.nodes=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodes_are_nodes : all (fun st=>match st with Snode _ _=>true|_=>false end) DUTFrontendPipelineControl.DUTFrontendPipelineControl.nodes=true.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids.
Lemma member st : List.In st DUTFrontendPipelineControl.DUTFrontendPipelineControl.nodes -> List.In st lo_module_0_stmts.
Proof. rewrite rows. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
 move=> i InList. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid InList). Qed.
Lemma actual_equations choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))) DUTFrontendPipelineControl.DUTFrontendPipelineControl.nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Node:=OX_N.all_list_member _ _ _ _ nodes_are_nodes Member.
 destruct st; try discriminate.
 apply ActualFlatEdgeView.view_nodes.
 apply snode_is_pending. exact (member _ Member).
Qed.
Print Assumptions actual_equations.
End DUTFrontendPipelineControlView.
