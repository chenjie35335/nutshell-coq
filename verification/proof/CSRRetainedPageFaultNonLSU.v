From Coq Require Import List ZArith PArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRRetainedPageFaultCancel CSRRetainedPageFaultOrigin CSRPendingQueryLsuSource BooleanNodeZero DUTMemoryRequestPipelineControl DUTMemoryRequestPipelineReturnBindings.
Module CSRRetainedPageFaultNonLSU.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma empty_query_no_hit{choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Empty.
 have Input:Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { by rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 view)(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.fit_one_zero _ Empty). }
 exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4936%num 3622%num 5440%num
 (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3622 view)(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5440 view)(or_introl Input)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4936%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3622%num)(@Eref VarOrder.T 5440%num))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 3 Logic.eq_refl))).
Qed.
Theorem prefix_non_lsu_no_hit choices inputs initial sample samples future final phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs final):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)<>from_nat 3 1 ->
 Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Whole Initialize Along Execute NonLSU.
 have Empty:=CSRPendingQueryLsuSource.CSRPendingQueryLsuSource.actual_non_lsu_query_disabled choices inputs initial sample samples future final phase previous edge_inputs view Whole Initialize Along Execute NonLSU.
 apply(empty_query_no_hit view). by rewrite Empty.
Qed.
Section Prefix.
Variable choices:LoFormalExpr.LoFormalExpr.invalid_choices.
Variable inputs:seq(VarOrder.T*seq bits).
Variables initial older s0 s1 s2:LoCircuit.LoCircuit.circuit_state.
Variables sample i0 i1 i2:seq(VarOrder.T*bits).
Variables samples future:seq(seq(VarOrder.T*bits)).
Variables p0 p1 p2:LoFormalExpr.LoFormalExpr.formal_phase.
Context(before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2).
Hypothesis Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future.
Hypothesis Initialize:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Execute:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some s1.
Theorem non_lsu_event_clear:
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)<>from_nat 3 1 ->
 (CSRRetainedPageFaultCancel.CSRRetainedPageFaultCancel.canceled(ActualRegisterLane.ActualRegisterLane.lane_store middle)\/
 CSRRetainedPageFaultCancel.CSRRetainedPageFaultCancel.no_response(ActualRegisterLane.ActualRegisterLane.lane_store middle)) ->
 Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=>NonLSU Event.
 have Hit:=prefix_non_lsu_no_hit choices inputs initial sample samples future s1 p1 s0 i1 middle Whole Initialize Along Execute NonLSU.
 have NoHit:is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true by rewrite Hit.
 exact(CSRRetainedPageFaultCancel.CSRRetainedPageFaultCancel.current_clear choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before middle after NoHit Event).
Qed.
Theorem non_lsu_fault_origin:
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)<>from_nat 3 1 ->
 (is_zero(Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false\/is_zero(Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false) ->
 CSRRetainedPageFaultOrigin.CSRRetainedPageFaultOrigin.response_origin(ActualRegisterLane.ActualRegisterLane.lane_store middle).
Proof.
 move=>NonLSU Fault.
 have Hit:=prefix_non_lsu_no_hit choices inputs initial sample samples future s1 p1 s0 i1 middle Whole Initialize Along Execute NonLSU.
 have NoHit:is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true by rewrite Hit.
 exact(CSRRetainedPageFaultOrigin.CSRRetainedPageFaultOrigin.current_fault_origin choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before middle after NoHit Fault).
Qed.
End Prefix.
Print Assumptions prefix_non_lsu_no_hit.
Print Assumptions non_lsu_event_clear.
Print Assumptions non_lsu_fault_origin.
End CSRRetainedPageFaultNonLSU.
