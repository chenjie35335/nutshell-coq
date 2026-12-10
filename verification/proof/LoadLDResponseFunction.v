From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLSUIdleInputsBindings DUTLSUIdleInputsTypes DUTLSUConditionalIdleEdge DUTLSUPartialFlagTypes DUTMemoryArbiterHandshake EXMemoryPendingFlowExecution EXFunctionHistoryRaw EXMemoryRequestPipelineOwner.
Module LoadLDResponseFunction.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.
Module Types:=DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.
Module PB:=DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.
Module PT:=DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.member_pending;cbn[B.statements List.In];tauto.
Ltac typ:=apply B.wire_type;cbn[B.wires List.In];tauto.
Ltac pmember:=apply PB.member_pending;cbn[PB.statements List.In];tauto.
Ltac ptyp:=apply PT.node_type_1;cbn[PT.targets_1 List.In];tauto.

Lemma idle_inner_function {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 44938%num(A.lane_store view)=[::false;false;false] ->
 Store.acc 44954%num(A.lane_store view)=C.fit(Fuint 7)(Store.acc 7966%num(A.lane_store view)).
Proof.
 move=>Idle.
 have T44938:TE.vtyp 44938%num(V.view_types view)=Fuint 3 by typ.
 have T41569:TE.vtyp 41569%num(V.view_types view)=Fuint 7 by typ.
 have T45024:TE.vtyp 45024%num(V.view_types view)=Fuint 7.
 { apply Types.node_type_7;cbn[Types.targets_7 List.In];tauto. }
 have G:=V.view_nodes view 44911%num
  (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 3)[::false;false;false])(@Eref VarOrder.T 44938%num))ltac:(member).
 have[_ Guard]:=P.node_legacy choices phase[::](V.view_types view)(A.lane_store view)_ _ G erefl.
 rewrite value_binary !P.value_ref !P.value_literal in Guard.
 cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite T44938 Idle in Guard.
 have TrueGuard:Store.acc 44911%num(A.lane_store view)=[::true]by exact Guard.
 have N:=V.view_nodes view 44953%num
  (@Emux VarOrder.T(@Eref VarOrder.T 44911%num)(@Eref VarOrder.T 41569%num)(@Eref VarOrder.T 45024%num))ltac:(member).
 have[_ Value]:=P.node_legacy choices phase[::](V.view_types view)(A.lane_store view)_ _ N erefl.
 rewrite P.value_mux !P.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T41569 T45024 TrueGuard in Value.
 rewrite ?Nat.max_id ?subnn ?zext0 in Value.
 change(Store.acc 44953%num(A.lane_store view)=C.fit(Fuint 7)(Store.acc 41569%num(A.lane_store view)))in Value.
 have Alias:=A.lane_reference_connection view 44954%num 44953%num 7 ltac:(member)ltac:(typ).
 have Input:=DUTLSUConditionalIdleEdge.DUTLSUConditionalIdleEdge.input_function choices phase previous inputs states view.
 by rewrite Alias Value Input !P.fit_idempotent.
Qed.

Lemma function3_no_partial {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 44954%num(A.lane_store view)=from_nat 7 3 ->Store.acc 45304%num(A.lane_store view)=[::false].
Proof.
 move=>Function.
 have InputType:TE.vtyp 44954%num(V.view_types view)=Fuint 7.
 { apply PB.wire_type;cbn[PB.wires List.In];tauto. }
 have CompareNode:=V.view_nodes view 45517%num
  (@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 44954%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))ltac:(pmember).
 have[_ Compare]:=P.node_legacy choices phase[::](V.view_types view)(A.lane_store view)_ _ CompareNode erefl.
 rewrite value_binary !P.value_ref !P.value_literal in Compare.
 cbn[LoFirrtl.type_of_fexpr]in Compare. rewrite InputType Function in Compare.
 have Zero:Store.acc 45517%num(A.lane_store view)=[::false]by exact Compare.
 have Left:TE.vtyp 45518%num(V.view_types view)=Fuint 1 by ptyp.
 have Right:TE.vtyp 45517%num(V.view_types view)=Fuint 1 by ptyp.
 have Node:=V.view_nodes view 45304%num
  (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45518%num)(@Eref VarOrder.T 45517%num))ltac:(pmember).
 have[_ Word]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase(V.view_types view)(A.lane_store view)45304%num 45518%num 45517%num Left Right Node.
 by rewrite Word Zero /= andbF.
Qed.

Theorem same_owner_response_function q choices inputs initial k previous edge_inputs states
 (view:V.edge_view choices(F.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output owner issue:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EF.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 T.ex_token tokens=Some owner ->stores owner=Some issue ->
 C.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7 3 ->
 Store.acc 44954%num(A.lane_store view)=from_nat 7 3 /\Store.acc 45304%num(A.lane_store view)=[::false].
Proof.
 move=>Initialize Along Execution Slot Recorded Function.
 have History:=EF.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output Execution.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(V.view_state view)(V.view_root view).
 have Idle:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.reached_idle choices inputs initial k(A.lane_store view)Initialize Along Reached.
 have[_ Raw]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions choices k states tokens stores Origin(V.view_state view)(V.view_root view)owner Slot.
 rewrite Recorded in Raw. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Raw.
 have Actual:Store.acc 44954%num(A.lane_store view)=from_nat 7 3.
 { by rewrite(idle_inner_function view Idle)Raw P.fit_idempotent Function. }
 exact(conj Actual(function3_no_partial view Actual)).
Qed.
Print Assumptions same_owner_response_function.
End LoadLDResponseFunction.
