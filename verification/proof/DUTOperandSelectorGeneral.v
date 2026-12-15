From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets ActualFlatEdgeView DUTISUOperandNodes DUTISUOperandView.
Module DUTOperandSelectorGeneral.

(* No decoded register index or source-type restriction. Each port uses only
   its actual source-kind and EX/WB availability bits. *)
Definition left_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16298;lo_module_0_stmt_16303;lo_module_0_stmt_16304;lo_module_0_stmt_16305;lo_module_0_stmt_16306;lo_module_0_stmt_16307;lo_module_0_stmt_16308;lo_module_0_stmt_16309].
Definition left_frontier (kind ex wb:bool) := [::(8103%num,(Fuint 1,[::kind]));(46007%num,(Fuint 1,[::ex]));(46181%num,(Fuint 1,[::wb]))].
Lemma selector_46144_certificate kind ex wb :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46144%num) (Fuint 1) [::kind]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (left_frontier kind ex wb) left_nodes) = true.
Proof. destruct kind,ex,wb; vm_compute; reflexivity. Qed.
Theorem selector_46144_value choices phase path te store kind ex wb :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (left_frontier kind ex wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) left_nodes ->
 TE.vtyp (46144%num) te = Fuint 1 /\ Store.acc (46144%num) store = [::kind].
Proof.
 move=> Frontier Equations.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations (selector_46144_certificate kind ex wb)).
Qed.
Print Assumptions selector_46144_value.
Lemma selector_46142_certificate kind ex wb :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46142%num) (Fuint 1) [::wb && ~~ex]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (left_frontier kind ex wb) left_nodes) = true.
Proof. destruct kind,ex,wb; vm_compute; reflexivity. Qed.
Theorem selector_46142_value choices phase path te store kind ex wb :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (left_frontier kind ex wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) left_nodes ->
 TE.vtyp (46142%num) te = Fuint 1 /\ Store.acc (46142%num) store = [::wb && ~~ex].
Proof.
 move=> Frontier Equations.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations (selector_46142_certificate kind ex wb)).
Qed.
Print Assumptions selector_46142_value.
Lemma selector_46141_certificate kind ex wb :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46141%num) (Fuint 1) [::(~~kind && ~~ex) && ~~wb]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (left_frontier kind ex wb) left_nodes) = true.
Proof. destruct kind,ex,wb; vm_compute; reflexivity. Qed.
Theorem selector_46141_value choices phase path te store kind ex wb :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (left_frontier kind ex wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) left_nodes ->
 TE.vtyp (46141%num) te = Fuint 1 /\ Store.acc (46141%num) store = [::(~~kind && ~~ex) && ~~wb].
Proof.
 move=> Frontier Equations.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations (selector_46141_certificate kind ex wb)).
Qed.
Print Assumptions selector_46141_value.
Lemma left_members : List.Forall (fun st => List.In st dut_isu_operand_statements) left_nodes.
Proof.
 unfold left_nodes.
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 0 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 25 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 26 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 29 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 30 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 31 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 32 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 33 right; left; reflexivity|].
 constructor.
Qed.
Theorem left_equations_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) left_nodes.
Proof.
 have Equations := dut_isu_operand_view_equations choices phase previous inputs states view.
 apply List.Forall_forall. move=> st Member.
 have Included := (proj1 (List.Forall_forall _ _) left_members) st Member.
 exact ((proj1 (List.Forall_forall _ _) Equations) st Included).
Qed.
Print Assumptions left_equations_in_view.
Definition right_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16352;lo_module_0_stmt_16353;lo_module_0_stmt_16354;lo_module_0_stmt_16355;lo_module_0_stmt_16356;lo_module_0_stmt_16357;lo_module_0_stmt_16358;lo_module_0_stmt_16359].
Definition right_frontier (kind ex wb:bool) := [::(8102%num,(Fuint 1,[::kind]));(46006%num,(Fuint 1,[::ex]));(46130%num,(Fuint 1,[::wb]))].
Lemma selector_46093_certificate kind ex wb :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46093%num) (Fuint 1) [::kind]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (right_frontier kind ex wb) right_nodes) = true.
Proof. destruct kind,ex,wb; vm_compute; reflexivity. Qed.
Theorem selector_46093_value choices phase path te store kind ex wb :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (right_frontier kind ex wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) right_nodes ->
 TE.vtyp (46093%num) te = Fuint 1 /\ Store.acc (46093%num) store = [::kind].
Proof.
 move=> Frontier Equations.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations (selector_46093_certificate kind ex wb)).
Qed.
Print Assumptions selector_46093_value.
Lemma selector_46092_certificate kind ex wb :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46092%num) (Fuint 1) [::wb && ~~ex]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (right_frontier kind ex wb) right_nodes) = true.
Proof. destruct kind,ex,wb; vm_compute; reflexivity. Qed.
Theorem selector_46092_value choices phase path te store kind ex wb :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (right_frontier kind ex wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) right_nodes ->
 TE.vtyp (46092%num) te = Fuint 1 /\ Store.acc (46092%num) store = [::wb && ~~ex].
Proof.
 move=> Frontier Equations.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations (selector_46092_certificate kind ex wb)).
Qed.
Print Assumptions selector_46092_value.
Lemma selector_46091_certificate kind ex wb :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46091%num) (Fuint 1) [::(~~kind && ~~ex) && ~~wb]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (right_frontier kind ex wb) right_nodes) = true.
Proof. destruct kind,ex,wb; vm_compute; reflexivity. Qed.
Theorem selector_46091_value choices phase path te store kind ex wb :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (right_frontier kind ex wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) right_nodes ->
 TE.vtyp (46091%num) te = Fuint 1 /\ Store.acc (46091%num) store = [::(~~kind && ~~ex) && ~~wb].
Proof.
 move=> Frontier Equations.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations (selector_46091_certificate kind ex wb)).
Qed.
Print Assumptions selector_46091_value.
Lemma right_members : List.Forall (fun st => List.In st dut_isu_operand_statements) right_nodes.
Proof.
 unfold right_nodes.
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 72 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 89 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 90 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 93 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 94 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 95 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 96 right; left; reflexivity|].
 apply List.Forall_cons; [unfold dut_isu_operand_statements; do 97 right; left; reflexivity|].
 constructor.
Qed.
Theorem right_equations_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) right_nodes.
Proof.
 have Equations := dut_isu_operand_view_equations choices phase previous inputs states view.
 apply List.Forall_forall. move=> st Member.
 have Included := (proj1 (List.Forall_forall _ _) right_members) st Member.
 exact ((proj1 (List.Forall_forall _ _) Equations) st Included).
Qed.
Print Assumptions right_equations_in_view.
End DUTOperandSelectorGeneral.
