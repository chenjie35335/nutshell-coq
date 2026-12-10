From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRProofSupportMscratchReference CSRProofSupportMscratchBindings CSRProofSupportMscratchSimulation ReferenceMscratchBranches.
Module CSRProofSupportMscratchSelectedAddress.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Theorem actual_non_hold_address {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store view in
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store<>14660%num -> Store.acc 15513%num store=from_nat 12 832.
Proof.
 move=> store NonHold.
 case Equal:(Store.acc 15513%num store==from_nat 12 832);first exact (eqP Equal).
 have Address:Store.acc 15513%num store<>from_nat 12 832.
 { move=> Same. rewrite Same eqxx in Equal. discriminate Equal. }
 have G15801:is_zero(Store.acc 15801%num store)=true.
 { rewrite (CSRProofSupportMscratchReference.CSRProofSupportMscratchReference.address_comparison_false view 15801%num (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_50636 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 1 right;left;reflexivity)) Address). reflexivity. }
 have G16730:is_zero(Store.acc 16730%num store)=true.
 { rewrite (CSRProofSupportMscratchReference.CSRProofSupportMscratchReference.address_comparison_false view 16730%num (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_49717 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 2 right;left;reflexivity)) Address). reflexivity. }
 have G17630:is_zero(Store.acc 17630%num store)=true.
 { rewrite (CSRProofSupportMscratchReference.CSRProofSupportMscratchReference.address_comparison_false view 17630%num (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_48823 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 3 right;left;reflexivity)) Address). reflexivity. }
 have G18589:is_zero(Store.acc 18589%num store)=true.
 { rewrite (CSRProofSupportMscratchReference.CSRProofSupportMscratchReference.address_comparison_false view 18589%num (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_47871 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 4 right;left;reflexivity)) Address). reflexivity. }
 have G19515:is_zero(Store.acc 19515%num store)=true.
 { rewrite (CSRProofSupportMscratchReference.CSRProofSupportMscratchReference.address_comparison_false view 19515%num (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_46952 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 5 right;left;reflexivity)) Address). reflexivity. }
 have G20417:is_zero(Store.acc 20417%num store)=true.
 { rewrite (CSRProofSupportMscratchReference.CSRProofSupportMscratchReference.address_comparison_false view 20417%num (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_46032 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 6 right;left;reflexivity)) Address). reflexivity. }
 exfalso. exact (NonHold (CSRProofSupportMscratchReference.CSRProofSupportMscratchReference.target_tests_hold_choice store G15801 G16730 G17630 G18589 G19515 G20417)).
Qed.
Lemma leaf_not_old op : List.In op CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.operations -> CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.reference_leaf op<>14660%num.
Proof. unfold CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.operations. intros [E|[E|[E|[E|[E|[E|False]]]]]];try contradiction;subst op;discriminate. Qed.
Corollary actual_selected_address {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.operations ->
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice (ActualRegisterLane.ActualRegisterLane.lane_store view)=CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.reference_leaf op ->
 Store.acc 15513%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832.
Proof.
 move=> Class Selected. apply (actual_non_hold_address view).
 rewrite Selected. exact (leaf_not_old op Class).
Qed.
Definition read_mode_support op (reference:Store.t) : Prop := match op with
 |2|3|6|7=>Store.acc 14551%num reference=from_nat 8 64 \/ Store.acc 14660%num reference=zeros 64
 |_=>True end.
Theorem actual_read_support {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.operations ->
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice (ActualRegisterLane.ActualRegisterLane.lane_store view)=CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.reference_leaf op ->
 read_mode_support op (ActualRegisterLane.ActualRegisterLane.lane_store view) -> CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.read_support op (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Class Selected Mode. have Address:=actual_selected_address view op Class Selected.
 unfold CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.operations in Class.
 destruct Class as [E|[E|[E|[E|[E|[E|False]]]]]];try contradiction;subst op;cbn [read_mode_support CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.read_support] in *;first [exact I|exact (conj Address Mode)].
Qed.
Print Assumptions actual_non_hold_address.
Print Assumptions actual_read_support.
End CSRProofSupportMscratchSelectedAddress.
