From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLSUIdleInputsBindings DUTLSUIdleInputsTypes DUTLSUConditionalIdleEdge DUTLSUPartialFlagTypes DUTMemoryArbiterHandshake EXMemoryPendingFlowExecution EXFunctionHistoryRaw EXMemoryRequestPipelineOwner.
Module LoadLDResponseFunction.












Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.member_pending;cbn[DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.statements List.In];tauto.
Ltac typ:=apply DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wire_type;cbn[DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires List.In];tauto.
Ltac pmember:=apply DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.member_pending;cbn[DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.statements List.In];tauto.
Ltac ptyp:=apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1;cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto.

Lemma idle_inner_function {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Idle.
 have T44938:TE.vtyp 44938%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have T41569:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by typ.
 have T45024:TE.vtyp 45024%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_7;cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_7 List.In];tauto. }
 have G:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44911%num
  (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 3)[::false;false;false])(@Eref VarOrder.T 44938%num))ltac:(member).
 have[_ Guard]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ G erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard.
 cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite T44938 Idle in Guard.
 have TrueGuard:Store.acc 44911%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Guard.
 have N:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44953%num
  (@Emux VarOrder.T(@Eref VarOrder.T 44911%num)(@Eref VarOrder.T 41569%num)(@Eref VarOrder.T 45024%num))ltac:(member).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T41569 T45024 TrueGuard in Value.
 rewrite ?Nat.max_id ?subnn ?zext0 in Value.
 change(Store.acc 44953%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 41569%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44954%num 44953%num 7 ltac:(member)ltac:(typ).
 have Input:=DUTLSUConditionalIdleEdge.DUTLSUConditionalIdleEdge.input_function choices phase previous inputs states view.
 by rewrite Alias Value Input !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.

Lemma function3_no_partial {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 3 ->Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Function.
 have InputType:TE.vtyp 44954%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wire_type;cbn[DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wires List.In];tauto. }
 have CompareNode:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45517%num
  (@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 44954%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))ltac:(pmember).
 have[_ Compare]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ CompareNode erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Compare.
 cbn[LoFirrtl.type_of_fexpr]in Compare. rewrite InputType Function in Compare.
 have Zero:Store.acc 45517%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact Compare.
 have Left:TE.vtyp 45518%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by ptyp.
 have Right:TE.vtyp 45517%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by ptyp.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45304%num
  (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45518%num)(@Eref VarOrder.T 45517%num))ltac:(pmember).
 have[_ Word]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45304%num 45518%num 45517%num Left Right Node.
 by rewrite Word Zero /= andbF.
Qed.

Theorem same_owner_response_function q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7 3 ->
 Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 3 /\Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Initialize Along Execution Slot Recorded Function.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output Execution.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Idle:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.reached_idle choices inputs initial k(ActualRegisterLane.ActualRegisterLane.lane_store view)Initialize Along Reached.
 have[_ Raw]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions choices k states tokens stores Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite Recorded in Raw. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Raw.
 have Actual:Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 3.
 { by rewrite(idle_inner_function view Idle)Raw ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Function. }
 exact(conj Actual(function3_no_partial view Actual)).
Qed.
Print Assumptions same_owner_response_function.
End LoadLDResponseFunction.
