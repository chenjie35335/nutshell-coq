From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.


Definition dut_operand_selector_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16298;lo_module_0_stmt_16303;lo_module_0_stmt_16304;lo_module_0_stmt_16305;lo_module_0_stmt_16306;lo_module_0_stmt_16307;lo_module_0_stmt_16308;lo_module_0_stmt_16309;lo_module_0_stmt_16310;lo_module_0_stmt_16352;lo_module_0_stmt_16353;lo_module_0_stmt_16354;lo_module_0_stmt_16355;lo_module_0_stmt_16356;lo_module_0_stmt_16357;lo_module_0_stmt_16358;lo_module_0_stmt_16359;lo_module_0_stmt_16360].
Definition dut_operand_selector_frontier (ex1 wb1 ex2 wb2:bool) := [::(46007%num,(Fuint 1,[::ex1]));(46181%num,(Fuint 1,[::wb1]));(46006%num,(Fuint 1,[::ex2]));(46130%num,(Fuint 1,[::wb2]));(8103%num,(Fuint 1,[::false]));(8102%num,(Fuint 1,[::false]));(8099%num,(Fuint 5,from_nat 5 2));(8098%num,(Fuint 5,from_nat 5 3))].
Lemma selector_46144_certificate ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46144%num) (Fuint 1) [::false]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (dut_operand_selector_frontier ex1 wb1 ex2 wb2) dut_operand_selector_nodes) = true.
Proof. destruct ex1,wb1,ex2,wb2; vm_compute; reflexivity. Qed.
Theorem selector_46144_value choices phase path te store ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) dut_operand_selector_nodes ->
 TE.vtyp (46144%num) te = Fuint 1 /\ Store.acc (46144%num) store = [::false].
Proof. move=> Frontiers Equations.
 exact (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations (selector_46144_certificate ex1 wb1 ex2 wb2)). Qed.
Print Assumptions selector_46144_value.
Lemma selector_46142_certificate ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46142%num) (Fuint 1) [::wb1 && ~~ex1]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (dut_operand_selector_frontier ex1 wb1 ex2 wb2) dut_operand_selector_nodes) = true.
Proof. destruct ex1,wb1,ex2,wb2; vm_compute; reflexivity. Qed.
Theorem selector_46142_value choices phase path te store ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) dut_operand_selector_nodes ->
 TE.vtyp (46142%num) te = Fuint 1 /\ Store.acc (46142%num) store = [::wb1 && ~~ex1].
Proof. move=> Frontiers Equations.
 exact (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations (selector_46142_certificate ex1 wb1 ex2 wb2)). Qed.
Print Assumptions selector_46142_value.
Lemma selector_46141_certificate ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46141%num) (Fuint 1) [::~~ex1 && ~~wb1]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (dut_operand_selector_frontier ex1 wb1 ex2 wb2) dut_operand_selector_nodes) = true.
Proof. destruct ex1,wb1,ex2,wb2; vm_compute; reflexivity. Qed.
Theorem selector_46141_value choices phase path te store ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) dut_operand_selector_nodes ->
 TE.vtyp (46141%num) te = Fuint 1 /\ Store.acc (46141%num) store = [::~~ex1 && ~~wb1].
Proof. move=> Frontiers Equations.
 exact (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations (selector_46141_certificate ex1 wb1 ex2 wb2)). Qed.
Print Assumptions selector_46141_value.
Lemma selector_46146_certificate ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46146%num) (Fuint 1) [::false]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (dut_operand_selector_frontier ex1 wb1 ex2 wb2) dut_operand_selector_nodes) = true.
Proof. destruct ex1,wb1,ex2,wb2; vm_compute; reflexivity. Qed.
Theorem selector_46146_value choices phase path te store ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) dut_operand_selector_nodes ->
 TE.vtyp (46146%num) te = Fuint 1 /\ Store.acc (46146%num) store = [::false].
Proof. move=> Frontiers Equations.
 exact (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations (selector_46146_certificate ex1 wb1 ex2 wb2)). Qed.
Print Assumptions selector_46146_value.
Lemma selector_46093_certificate ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46093%num) (Fuint 1) [::false]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (dut_operand_selector_frontier ex1 wb1 ex2 wb2) dut_operand_selector_nodes) = true.
Proof. destruct ex1,wb1,ex2,wb2; vm_compute; reflexivity. Qed.
Theorem selector_46093_value choices phase path te store ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) dut_operand_selector_nodes ->
 TE.vtyp (46093%num) te = Fuint 1 /\ Store.acc (46093%num) store = [::false].
Proof. move=> Frontiers Equations.
 exact (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations (selector_46093_certificate ex1 wb1 ex2 wb2)). Qed.
Print Assumptions selector_46093_value.
Lemma selector_46092_certificate ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46092%num) (Fuint 1) [::wb2 && ~~ex2]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (dut_operand_selector_frontier ex1 wb1 ex2 wb2) dut_operand_selector_nodes) = true.
Proof. destruct ex1,wb1,ex2,wb2; vm_compute; reflexivity. Qed.
Theorem selector_46092_value choices phase path te store ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) dut_operand_selector_nodes ->
 TE.vtyp (46092%num) te = Fuint 1 /\ Store.acc (46092%num) store = [::wb2 && ~~ex2].
Proof. move=> Frontiers Equations.
 exact (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations (selector_46092_certificate ex1 wb1 ex2 wb2)). Qed.
Print Assumptions selector_46092_value.
Lemma selector_46091_certificate ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46091%num) (Fuint 1) [::~~ex2 && ~~wb2]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (dut_operand_selector_frontier ex1 wb1 ex2 wb2) dut_operand_selector_nodes) = true.
Proof. destruct ex1,wb1,ex2,wb2; vm_compute; reflexivity. Qed.
Theorem selector_46091_value choices phase path te store ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) dut_operand_selector_nodes ->
 TE.vtyp (46091%num) te = Fuint 1 /\ Store.acc (46091%num) store = [::~~ex2 && ~~wb2].
Proof. move=> Frontiers Equations.
 exact (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations (selector_46091_certificate ex1 wb1 ex2 wb2)). Qed.
Print Assumptions selector_46091_value.
Lemma selector_46095_certificate ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46095%num) (Fuint 1) [::false]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (dut_operand_selector_frontier ex1 wb1 ex2 wb2) dut_operand_selector_nodes) = true.
Proof. destruct ex1,wb1,ex2,wb2; vm_compute; reflexivity. Qed.
Theorem selector_46095_value choices phase path te store ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) dut_operand_selector_nodes ->
 TE.vtyp (46095%num) te = Fuint 1 /\ Store.acc (46095%num) store = [::false].
Proof. move=> Frontiers Equations.
 exact (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations (selector_46095_certificate ex1 wb1 ex2 wb2)). Qed.
Print Assumptions selector_46095_value.
