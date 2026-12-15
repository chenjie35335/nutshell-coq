From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadAcceptedRawResponse EXMemoryPendingFlowExecution DUTLSUOuterCompletionBindings DUTLSUOuterCompletionRun EXMemoryRequestPipelineOwner.
Module LoadAcceptedNonAtomicControls.








Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)[::18058]=[::lo_module_0_stmt_18058].
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds:all(fun i=>i<size lo_module_0_stmts)[::18058]=true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter[::lo_module_0_stmt_18058]=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Local Transparent LoCircuit.LoCircuit.pending.
Lemma atomic_pending:List.In lo_module_0_stmt_18058(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 have Member:List.In lo_module_0_stmt_18058[::lo_module_0_stmt_18058]by left.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Selected:=Member. rewrite <-selected_slice in Selected.
   apply(selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts[::18058]).
   + intros i In. exact(OX_N.all_list_member _ _ _ _ selected_bounds In).
   + exact Selected.
 - exact(OX_N.all_list_member _ _ _ _ selected_filter Member).
Qed.
Local Opaque LoCircuit.LoCircuit.pending.

Lemma idle_atomic_selector {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 Store.acc 44998%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Idle.
 have InputType:TE.vtyp 44938%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
 { apply DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wire_type.
   cbn[DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wires List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44998%num
  (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44938%num)(@Econst VarOrder.T(Fuint 3)[::true;true;true]))atomic_pending.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite InputType Idle in Value.
 exact Value.
Qed.

(* Both controls follow the original Along noA and actual prefix run.
   They are not additional noSC/noAtomic environment assumptions. *)
Theorem execution_controls q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 Store.acc 44996%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 44998%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Initialize Along Execution.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  k previous edge_inputs states view tokens stores entry labels cache query output Execution.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached
  q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output
  History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Idle:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.reached_idle
  choices inputs initial k(ActualRegisterLane.ActualRegisterLane.lane_store view)Initialize Along Reached.
 have Prefix:EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)states.
 { destruct Execution;assumption. }
 destruct Prefix as[sample[samples[future[Whole Run]]]].
 split.
 - exact(@DUTLSUOuterCompletionRun.DUTLSUOuterCompletionRun.no_sc choices inputs initial sample samples future states(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view Whole Initialize Along Run).
 - exact(idle_atomic_selector view Idle).
Qed.

Theorem execution_accepted_result q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output payload:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoadAcceptedRawResponse.LoadAcceptedRawResponse.accepted_result(ActualRegisterLane.ActualRegisterLane.lane_store view)payload=
  (if is_zero(Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then payload else LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 45303%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Initialize Along Execution.
 have[SC Atomic]:=execution_controls q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along Execution.
 by rewrite /LoadAcceptedRawResponse.LoadAcceptedRawResponse.accepted_result SC Atomic.
Qed.
Print Assumptions execution_accepted_result.
End LoadAcceptedNonAtomicControls.
