From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CSRProofSupportMscratchReadOnlyBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone ReferenceMscratchBranches MscratchWDataReferenceMath.
Module CSRProofSupportMscratchReferenceReadOnly.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Lemma zero_index_guard {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) guard :
 List.In (@Snode VarOrder.T guard (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T 21679%num) (@Econst VarOrder.T (Fuint 1) [::false]))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 Store.acc 21679%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5 ->
 Store.acc guard (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Pending Zero.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ guard _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view guard _ Pending) Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite (MscratchWDataReferenceMath.MscratchWDataReferenceMath.type_21679 view) Zero in Value.
 vm_compute in Value. exact Value.
Qed.
Lemma read_only_choice (store:Store.t) :
 is_zero(Store.acc 15453%num store)=true ->
 is_zero(Store.acc 16383%num store)=true ->
 is_zero(Store.acc 18242%num store)=true ->
 is_zero(Store.acc 19168%num store)=true ->
 is_zero(Store.acc 17133%num store)=true ->
 is_zero(Store.acc 19917%num store)=true ->
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store = 14660%num.
Proof.
 intros G15453 G16383 G18242 G19168 OverwriteImmediate OverwriteRegister.
 have Hchoice_14660:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14660 store = 14660%num by reflexivity.
 have Hchoice_19035:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19035 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19035. rewrite OverwriteRegister. exact Hchoice_14660. }
 have Hchoice_19132:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19132 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19132. rewrite G19168. exact Hchoice_19035. }
 have Hchoice_19036:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19036 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_19036. case: (is_zero (Store.acc 19110%num store)); assumption. }
 have Hchoice_18109:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18109 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18109. case: (is_zero (Store.acc 18992%num store)); assumption. }
 have Hchoice_18206:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18206 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18206. rewrite G18242. exact Hchoice_18109. }
 have Hchoice_18110:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18110 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_18110. case: (is_zero (Store.acc 18184%num store)); assumption. }
 have Hchoice_17176:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_17176 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_17176. case: (is_zero (Store.acc 18066%num store)); assumption. }
 have Hchoice_16250:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16250 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16250. rewrite OverwriteImmediate. exact Hchoice_17176. }
 have Hchoice_16347:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16347 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16347. rewrite G16383. exact Hchoice_16250. }
 have Hchoice_16251:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16251 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_16251. case: (is_zero (Store.acc 16325%num store)); assumption. }
 have Hchoice_15319:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15319 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15319. case: (is_zero (Store.acc 16207%num store)); assumption. }
 have Hchoice_15417:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15417 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15417. rewrite G15453. exact Hchoice_15319. }
 have Hchoice_15320:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15320 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_15320. case: (is_zero (Store.acc 15395%num store)); assumption. }
 have Hchoice_14661:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14661 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14661. case: (is_zero (Store.acc 15276%num store)); assumption. }
 have Hchoice_14573:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14573 store = 14660%num.
 { unfold ReferenceMscratchBranches.ReferenceMscratchBranches.choice_14573. case: (is_zero (Store.acc 9772%num store)); assumption. }
 have Hchoice_10198:ReferenceMscratchBranches.ReferenceMscratchBranches.choice_10198 store = 14660%num := Hchoice_14573.
 exact Hchoice_10198.
Qed.
Theorem actual_zero_index_holds {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 21679%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5 ->
 is_zero(Store.acc 17133%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 19917%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9834%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 Store.acc 14660%num (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 intros Zero OverwriteImmediate OverwriteRegister.
 have G15453:=zero_index_guard view 15453%num
 (CSRProofSupportMscratchReadOnlyBindings.CSRProofSupportMscratchReadOnlyBindings.pending lo_module_0_stmt_29079 ltac:(unfold CSRProofSupportMscratchReadOnlyBindings.CSRProofSupportMscratchReadOnlyBindings.statements;do 0 right;left;reflexivity)) Zero.
 have G16383:=zero_index_guard view 16383%num
 (CSRProofSupportMscratchReadOnlyBindings.CSRProofSupportMscratchReadOnlyBindings.pending lo_module_0_stmt_29228 ltac:(unfold CSRProofSupportMscratchReadOnlyBindings.CSRProofSupportMscratchReadOnlyBindings.statements;do 1 right;left;reflexivity)) Zero.
 have G18242:=zero_index_guard view 18242%num
 (CSRProofSupportMscratchReadOnlyBindings.CSRProofSupportMscratchReadOnlyBindings.pending lo_module_0_stmt_29521 ltac:(unfold CSRProofSupportMscratchReadOnlyBindings.CSRProofSupportMscratchReadOnlyBindings.statements;do 2 right;left;reflexivity)) Zero.
 have G19168:=zero_index_guard view 19168%num
 (CSRProofSupportMscratchReadOnlyBindings.CSRProofSupportMscratchReadOnlyBindings.pending lo_module_0_stmt_29670 ltac:(unfold CSRProofSupportMscratchReadOnlyBindings.CSRProofSupportMscratchReadOnlyBindings.statements;do 3 right;left;reflexivity)) Zero.
 rewrite ReferenceMscratchBranches.ReferenceMscratchBranches.actual_next.
 have Choice:=read_only_choice (ActualRegisterLane.ActualRegisterLane.lane_store view).
 rewrite G15453 G16383 G18242 G19168 in Choice.
 exact (f_equal (fun id=>Store.acc id (ActualRegisterLane.ActualRegisterLane.lane_store view)) (Choice Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl OverwriteImmediate OverwriteRegister)).
Qed.
Print Assumptions actual_zero_index_holds.
End CSRProofSupportMscratchReferenceReadOnly.
