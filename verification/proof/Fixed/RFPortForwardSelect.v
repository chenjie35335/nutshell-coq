From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerWiring.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows.
From NutFixed Require Import ForwardNodes.
Import ForwardNodes.ForwardNodes.
From NutProof Require ValueFlowCertificates.
From NutProof Require Import ValueFlowTypedTargets.
From NutFixed Require Import DUTAdd64Cone.
Module RFForwardSelectors.
Definition left_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16551;lo_module_0_stmt_16556;lo_module_0_stmt_16557;lo_module_0_stmt_16558;lo_module_0_stmt_16559;lo_module_0_stmt_16560;lo_module_0_stmt_16561;lo_module_0_stmt_16562].
Definition left_frontier (kind ex wb:bool) := [::(8503%num,(Fuint 1,[::kind]));(81222%num,(Fuint 1,[::ex]));(81396%num,(Fuint 1,[::wb]))].
Lemma selector_46144_certificate kind ex wb :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (81359%num) (Fuint 1) [::kind]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (left_frontier kind ex wb) left_nodes) = true.
Proof. destruct kind,ex,wb; vm_compute; reflexivity. Qed.
Theorem selector_46144_value choices phase path te store kind ex wb :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (left_frontier kind ex wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) left_nodes ->
 TE.vtyp (81359%num) te = Fuint 1 /\ Store.acc (81359%num) store = [::kind].
Proof.
 move=> Frontier Equations.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations (selector_46144_certificate kind ex wb)).
Qed.
Lemma selector_46142_certificate kind ex wb :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (81357%num) (Fuint 1) [::wb && ~~ex]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (left_frontier kind ex wb) left_nodes) = true.
Proof. destruct kind,ex,wb; vm_compute; reflexivity. Qed.
Theorem selector_46142_value choices phase path te store kind ex wb :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (left_frontier kind ex wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) left_nodes ->
 TE.vtyp (81357%num) te = Fuint 1 /\ Store.acc (81357%num) store = [::wb && ~~ex].
Proof.
 move=> Frontier Equations.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations (selector_46142_certificate kind ex wb)).
Qed.
Lemma selector_46141_certificate kind ex wb :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (81356%num) (Fuint 1) [::(~~kind && ~~ex) && ~~wb]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (left_frontier kind ex wb) left_nodes) = true.
Proof. destruct kind,ex,wb; vm_compute; reflexivity. Qed.
Theorem selector_46141_value choices phase path te store kind ex wb :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (left_frontier kind ex wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) left_nodes ->
 TE.vtyp (81356%num) te = Fuint 1 /\ Store.acc (81356%num) store = [::(~~kind && ~~ex) && ~~wb].
Proof.
 move=> Frontier Equations.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations (selector_46141_certificate kind ex wb)).
Qed.
Definition right_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16605;lo_module_0_stmt_16606;lo_module_0_stmt_16607;lo_module_0_stmt_16608;lo_module_0_stmt_16609;lo_module_0_stmt_16610;lo_module_0_stmt_16611;lo_module_0_stmt_16612].
Definition right_frontier (kind ex wb:bool) := [::(8502%num,(Fuint 1,[::kind]));(81221%num,(Fuint 1,[::ex]));(81345%num,(Fuint 1,[::wb]))].
Lemma selector_46093_certificate kind ex wb :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (81308%num) (Fuint 1) [::kind]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (right_frontier kind ex wb) right_nodes) = true.
Proof. destruct kind,ex,wb; vm_compute; reflexivity. Qed.
Theorem selector_46093_value choices phase path te store kind ex wb :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (right_frontier kind ex wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) right_nodes ->
 TE.vtyp (81308%num) te = Fuint 1 /\ Store.acc (81308%num) store = [::kind].
Proof.
 move=> Frontier Equations.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations (selector_46093_certificate kind ex wb)).
Qed.
Lemma selector_46092_certificate kind ex wb :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (81307%num) (Fuint 1) [::wb && ~~ex]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (right_frontier kind ex wb) right_nodes) = true.
Proof. destruct kind,ex,wb; vm_compute; reflexivity. Qed.
Theorem selector_46092_value choices phase path te store kind ex wb :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (right_frontier kind ex wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) right_nodes ->
 TE.vtyp (81307%num) te = Fuint 1 /\ Store.acc (81307%num) store = [::wb && ~~ex].
Proof.
 move=> Frontier Equations.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations (selector_46092_certificate kind ex wb)).
Qed.
Lemma selector_46091_certificate kind ex wb :
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (81306%num) (Fuint 1) [::(~~kind && ~~ex) && ~~wb]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (right_frontier kind ex wb) right_nodes) = true.
Proof. destruct kind,ex,wb; vm_compute; reflexivity. Qed.
Theorem selector_46091_value choices phase path te store kind ex wb :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (right_frontier kind ex wb) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) right_nodes ->
 TE.vtyp (81306%num) te = Fuint 1 /\ Store.acc (81306%num) store = [::(~~kind && ~~ex) && ~~wb].
Proof.
 move=> Frontier Equations.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations (selector_46091_certificate kind ex wb)).
Qed.
Lemma left_ok : all (check_node dictionary) left_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma right_ok : all (check_node dictionary) right_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma operand_or_zero_left width word : size word = width -> orB (zeros width) word = word.
Proof. move=> Width. rewrite -Width. exact (or0B word). Qed.
Lemma operand_or_zero_right width word : size word = width -> orB word (zeros width) = word.
Proof. move=> Width. rewrite -Width. exact (orB0 word). Qed.
Definition operand_mask64 enabled word := if enabled then low 64 word else zeros 64.
Lemma operand_mask64_size enabled word : size (operand_mask64 enabled word) = 64.
Proof. destruct enabled; cbn[operand_mask64]; [exact (size_low _ _)|exact (size_zeros _)]. Qed.
Theorem operand_forward_mux ex wb exdata wbdata rfdata :
 orB (orB (orB (zeros 64) (operand_mask64 ex exdata))
 (operand_mask64 (wb && ~~ex) wbdata))
 (operand_mask64 (~~ex && ~~wb) rfdata) =
 low 64 (if ex then exdata else if wb then wbdata else rfdata).
Proof.
 destruct ex,wb; cbn[operand_mask64 andb negb].
 all: repeat first [rewrite (operand_or_zero_left _ _ (size_low _ _)) |
 rewrite (operand_or_zero_right _ _ (size_low _ _)) |
 rewrite (operand_or_zero_left _ _ (size_zeros _))].
 all: reflexivity.
Qed.

Lemma fit_or64 left right : size left = 64 -> size right = 64 ->
 DAC.fit (Fuint 64) (orB left right) = orB left right.
Proof. move=> Left Right. apply dut_fit_at_width. rewrite size_orB Left Right. reflexivity. Qed.
Theorem operand_fitted_forward_mux ex wb exdata wbdata rfdata :
 DAC.fit (Fuint 64) (orB
 (DAC.fit (Fuint 64) (orB
 (DAC.fit (Fuint 64) (orB (zeros 64) (operand_mask64 ex exdata)))
 (operand_mask64 (wb && ~~ex) wbdata)))
 (operand_mask64 (~~ex && ~~wb) rfdata)) =
 low 64 (if ex then exdata else if wb then wbdata else rfdata).
Proof.
 rewrite !fit_or64; try solve [rewrite ?dut_fit_uint_low !size_low ?size_orB !operand_mask64_size ?size_zeros; reflexivity].
 exact (operand_forward_mux ex wb exdata wbdata rfdata).
 all: repeat first [rewrite dut_fit_uint_low | rewrite size_low | rewrite size_orB | rewrite operand_mask64_size | rewrite size_zeros].
 all: reflexivity.
Qed.
Print Assumptions operand_fitted_forward_mux.
End RFForwardSelectors.
