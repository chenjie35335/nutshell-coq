From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CSRProofSupportMscratchDomain CSRProofSupportMscratchBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone ReferenceMscratchBranches ReferenceMscratchReadTypes MscratchRegisterStep MscratchRegisterBindings.
Module CSRProofSupportMscratchReference.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma address_type {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp 15513%num (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12.
Proof. exact (ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view 15513%num ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 13 right;left;reflexivity)). Qed.
Lemma address_width {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size (Store.acc 15513%num (ActualRegisterLane.ActualRegisterLane.lane_store view))= 12.
Proof.
 have AddrType:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view 35934%num ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 12 right;left;reflexivity).
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15513%num _ (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_29073 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;left;reflexivity)).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 15513%num _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite AddrType in Value. rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Lemma address_comparison_false {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) guard :
 List.In (@Snode VarOrder.T guard (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 15513%num) (@Econst VarOrder.T (Fuint 12) (from_nat 12 832)))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 Store.acc 15513%num (ActualRegisterLane.ActualRegisterLane.lane_store view) <> from_nat 12 832 ->
 Store.acc guard (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Pending Address. have AddrType:=address_type view. have Width:=address_width view.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ guard _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view guard _ Pending) Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite AddrType size_from_nat subnn zext0 in Value.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in Value.
 rewrite Width size_from_nat maxnn subnn !zext0 in Value.
 case Equal:(Store.acc 15513%num (ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 12 832).
 - move/eqP:Equal=>Equal. exfalso. exact (Address Equal).
 - rewrite Equal in Value. exact Value.
Qed.
Lemma target_tests_hold_choice (store:Store.t) :
 is_zero (Store.acc 15801%num store)=true ->
 is_zero (Store.acc 16730%num store)=true ->
 is_zero (Store.acc 17630%num store)=true ->
 is_zero (Store.acc 18589%num store)=true ->
 is_zero (Store.acc 19515%num store)=true ->
 is_zero (Store.acc 20417%num store)=true ->
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store= 14660%num.
Proof.
 intros G15801 G16730 G17630 G18589 G19515 G20417.
 have Hchoice_14660:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14660 store= 14660%num by reflexivity.
 have Hchoice_20093:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_20093 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_20093. rewrite G20417. exact Hchoice_14660. }
 have Hchoice_20035:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_20035 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_20035. case: (is_zero (Store.acc 20071%num store)); assumption. }
 have Hchoice_19940:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19940 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19940. case: (is_zero (Store.acc 20013%num store)); assumption. }
 have Hchoice_19035:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19035 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19035. case: (is_zero (Store.acc 19917%num store)); assumption. }
 have Hchoice_19216:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19216 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19216. rewrite G19515. exact Hchoice_19035. }
 have Hchoice_19190:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19190 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19190. case: (is_zero (Store.acc 19194%num store)); assumption. }
 have Hchoice_19132:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19132 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19132. case: (is_zero (Store.acc 19168%num store)); assumption. }
 have Hchoice_19036:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19036 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19036. case: (is_zero (Store.acc 19110%num store)); assumption. }
 have Hchoice_18109:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18109 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18109. case: (is_zero (Store.acc 18992%num store)); assumption. }
 have Hchoice_18290:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18290 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18290. rewrite G18589. exact Hchoice_18109. }
 have Hchoice_18264:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18264 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18264. case: (is_zero (Store.acc 18268%num store)); assumption. }
 have Hchoice_18206:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18206 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18206. case: (is_zero (Store.acc 18242%num store)); assumption. }
 have Hchoice_18110:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18110 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18110. case: (is_zero (Store.acc 18184%num store)); assumption. }
 have Hchoice_17176:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_17176 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_17176. case: (is_zero (Store.acc 18066%num store)); assumption. }
 have Hchoice_17331:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_17331 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_17331. rewrite G17630. exact Hchoice_17176. }
 have Hchoice_17273:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_17273 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_17273. case: (is_zero (Store.acc 17309%num store)); assumption. }
 have Hchoice_17177:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_17177 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_17177. case: (is_zero (Store.acc 17251%num store)); assumption. }
 have Hchoice_16250:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16250 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16250. case: (is_zero (Store.acc 17133%num store)); assumption. }
 have Hchoice_16431:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16431 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16431. rewrite G16730. exact Hchoice_16250. }
 have Hchoice_16405:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16405 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16405. case: (is_zero (Store.acc 16409%num store)); assumption. }
 have Hchoice_16347:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16347 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16347. case: (is_zero (Store.acc 16383%num store)); assumption. }
 have Hchoice_16251:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16251 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16251. case: (is_zero (Store.acc 16325%num store)); assumption. }
 have Hchoice_15319:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15319 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15319. case: (is_zero (Store.acc 16207%num store)); assumption. }
 have Hchoice_15501:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15501 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15501. rewrite G15801. exact Hchoice_15319. }
 have Hchoice_15475:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15475 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15475. case: (is_zero (Store.acc 15479%num store)); assumption. }
 have Hchoice_15417:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15417 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15417. case: (is_zero (Store.acc 15453%num store)); assumption. }
 have Hchoice_15320:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15320 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15320. case: (is_zero (Store.acc 15395%num store)); assumption. }
 have Hchoice_14661:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14661 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14661. case: (is_zero (Store.acc 15276%num store)); assumption. }
 have Hchoice_14573:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14573 store= 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14573. case: (is_zero (Store.acc 9772%num store)); assumption. }
 have Hchoice_10198:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_10198 store= 14660%num by exact Hchoice_14573.
 exact Hchoice_10198.
Qed.
Theorem supported_output_holds {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 CSRProofSupportMscratchDomain.CSRProofSupportMscratchDomain.reference_no_target_access (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 9834%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 14660%num (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 intros [Invalid|[NonCSR|Address]].
 - exact (ReferenceMscratchBranches.ReferenceMscratchBranches.invalid_holds view Invalid).
 - apply (ReferenceMscratchBranches.ReferenceMscratchBranches.non_csr_holds view).
   + exact (NonCSR 15276%num ltac:(unfold CSRProofSupportMscratchDomain.CSRProofSupportMscratchDomain.reference_csr_cases;do 0 right;left;reflexivity)).
   + exact (NonCSR 16207%num ltac:(unfold CSRProofSupportMscratchDomain.CSRProofSupportMscratchDomain.reference_csr_cases;do 1 right;left;reflexivity)).
   + exact (NonCSR 17133%num ltac:(unfold CSRProofSupportMscratchDomain.CSRProofSupportMscratchDomain.reference_csr_cases;do 2 right;left;reflexivity)).
   + exact (NonCSR 18066%num ltac:(unfold CSRProofSupportMscratchDomain.CSRProofSupportMscratchDomain.reference_csr_cases;do 3 right;left;reflexivity)).
   + exact (NonCSR 18992%num ltac:(unfold CSRProofSupportMscratchDomain.CSRProofSupportMscratchDomain.reference_csr_cases;do 4 right;left;reflexivity)).
   + exact (NonCSR 19917%num ltac:(unfold CSRProofSupportMscratchDomain.CSRProofSupportMscratchDomain.reference_csr_cases;do 5 right;left;reflexivity)).
 - rewrite ReferenceMscratchBranches.ReferenceMscratchBranches.actual_next. have Choice:=target_tests_hold_choice (ActualRegisterLane.ActualRegisterLane.lane_store view).
   have G15801:is_zero (Store.acc 15801%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite (address_comparison_false view 15801%num (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_50636 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 1 right;left;reflexivity)) Address). reflexivity. }
   have G16730:is_zero (Store.acc 16730%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite (address_comparison_false view 16730%num (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_49717 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 2 right;left;reflexivity)) Address). reflexivity. }
   have G17630:is_zero (Store.acc 17630%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite (address_comparison_false view 17630%num (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_48823 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 3 right;left;reflexivity)) Address). reflexivity. }
   have G18589:is_zero (Store.acc 18589%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite (address_comparison_false view 18589%num (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_47871 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 4 right;left;reflexivity)) Address). reflexivity. }
   have G19515:is_zero (Store.acc 19515%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite (address_comparison_false view 19515%num (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_46952 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 5 right;left;reflexivity)) Address). reflexivity. }
   have G20417:is_zero (Store.acc 20417%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite (address_comparison_false view 20417%num (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_46032 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 6 right;left;reflexivity)) Address). reflexivity. }
   rewrite (Choice G15801 G16730 G17630 G18589 G19515 G20417). reflexivity.
Qed.
Print Assumptions supported_output_holds.
End CSRProofSupportMscratchReference.
