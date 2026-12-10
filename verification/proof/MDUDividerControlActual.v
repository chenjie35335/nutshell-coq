From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDUDividerControlBindings MDUDividerControlMath MDUDividerStateRegister NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes X0ConnectionEquations ParameterizedRFTransitionCone MDUMultiplierOutputSelection EffectiveWriteIntent RFWriteCone ValueFlowCertificates.
Module MDUDividerControlActual.
Definition fields:seq(VarOrder.T*fgtyp):=[::(44392%num,Fuint 1);(44393%num,Fuint 1);(44420%num,Fuint 1);(44423%num,Fuint 1)].
Definition checked_types:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma types_certificate:checked_types=true.
Proof. vm_compute. reflexivity. Qed.
Lemma state_initial:TE.vtyp 44509%num(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)=Fuint 3.
Proof. vm_compute. reflexivity. Qed.
Lemma state_frame:all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside 44509%num)lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodes_prefix:MDUDividerControlBindings.MDUDividerControlBindings.statements=MDUDividerControlMath.MDUDividerControlMath.nodes++[::lo_module_0_stmt_18560;lo_module_0_stmt_18586;lo_module_0_stmt_18587;lo_module_0_stmt_18703;lo_module_0_stmt_18704].
Proof. reflexivity. Qed.
Lemma nodes_are_nodes:all(fun st=>match st with Snode _ _=>true|_=>false end)MDUDividerControlMath.MDUDividerControlMath.nodes=true.
Proof. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result lo_module_0_stmts LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.pending.
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In(id,Fuint 1)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=types_certificate. unfold checked_types in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id(Fuint 1)Found).
Qed.
Ltac member:=apply MDUDividerControlBindings.MDUDividerControlBindings.pending;cbn[MDUDividerControlBindings.MDUDividerControlBindings.statements List.In];tauto.
Ltac typ:=apply field_type;cbn[fields List.In];tauto.
Theorem actual_equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))MDUDividerControlMath.MDUDividerControlMath.nodes.
Proof.
 apply List.Forall_forall. move=>st Member.
 have Node:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ nodes_are_nodes Member.
 have Pending:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply MDUDividerControlBindings.MDUDividerControlBindings.pending. rewrite nodes_prefix. apply List.in_or_app. by left. }
 destruct st;try discriminate Node. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem ready_equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))MDUDividerControlMath.MDUDividerControlMath.ready_nodes.
Proof.
 constructor;last constructor. apply(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). member.
Qed.
Theorem terminal_bit {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 44542%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 exists bit,Store.acc 44542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 have[T Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44542%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44542%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44497%num)(@Econst VarOrder.T(Fuint 6)[::true;true;true;true;true;true]))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 44542%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T.
 split;first exact T.
 apply EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit.
 by rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem actual_control {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)s:
 s<5 ->Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 s ->
 exists valid terminal reset,
 Store.acc 44392%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::valid] /\
 Store.acc 44542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::terminal] /\
 Store.acc 44393%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] /\
 Store.acc 44423%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::s==0] /\
 Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::s==4] /\
 Store.acc 44509%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3(if reset then 0 else MDUDividerControlMath.MDUDividerControlMath.next_state s valid terminal) /\
 Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(s==0)&&valid].
Proof.
 move=>Bound State.
 have StateType:=ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view 44509%num(Fuint 3)state_initial state_frame.
 have InputPort:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44392%num 44391%num 1 ltac:(member)ltac:(typ).
 have ResetPort:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44393%num 41552%num 1 ltac:(member)ltac:(typ).
 have[valid ValidFit]:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.bit_of_fit(Store.acc 44391%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Valid:Store.acc 44392%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::valid] by rewrite InputPort ValidFit.
 have[reset ResetFit]:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.bit_of_fit(Store.acc 41552%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Reset:Store.acc 44393%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] by rewrite ResetPort ResetFit.
 have[TerminalType[terminal Terminal]]:=terminal_bit view.
 have ReadyFrontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(MDUDividerControlMath.MDUDividerControlMath.ready_frontier s).
 { constructor;last constructor. exact(conj StateType State). }
 have[ReadyType ReadyNode]:=MDUDividerControlMath.MDUDividerControlMath.ready_value choices phase[::]_ _ s Bound ReadyFrontier(ready_equations view).
 have ReadyPort:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44423%num 44512%num 1 ltac:(member)ltac:(typ).
 have Ready:Store.acc 44423%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::s==0] by rewrite ReadyPort ReadyNode MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.fit_bit.
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(MDUDividerControlMath.MDUDividerControlMath.frontier s valid terminal).
 { constructor;first exact(conj StateType State).
   constructor;first(split;[typ|exact Valid]).
   constructor;first exact(conj TerminalType Terminal).
   constructor;first(split;[typ|exact Ready]). constructor. }
 have Equations:=actual_equations view.
 have[NextType NextWord]:=MDUDividerControlMath.MDUDividerControlMath.control_value choices phase[::]_ _ s valid terminal 44508%num(Fuint 3)(from_nat 3(MDUDividerControlMath.MDUDividerControlMath.next_state s valid terminal))Bound Frontier Equations ltac:(cbn[MDUDividerControlMath.MDUDividerControlMath.targets List.In];tauto).
 have[OutType OutWord]:=MDUDividerControlMath.MDUDividerControlMath.control_value choices phase[::]_ _ s valid terminal 44511%num(Fuint 1)[::s==4]Bound Frontier Equations ltac:(cbn[MDUDividerControlMath.MDUDividerControlMath.targets List.In];tauto).
 have[NewType NewWord]:=MDUDividerControlMath.MDUDividerControlMath.control_value choices phase[::]_ _ s valid terminal 44523%num(Fuint 1)[::(s==0)&&valid]Bound Frontier Equations ltac:(cbn[MDUDividerControlMath.MDUDividerControlMath.targets List.In];tauto).
 have OutPort:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44420%num 44511%num 1 ltac:(member)ltac:(typ).
 have Out:Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::s==4] by rewrite OutPort OutWord MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.fit_bit.
 have Next:Store.acc 44509%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3(if reset then 0 else MDUDividerControlMath.MDUDividerControlMath.next_state s valid terminal).
 { rewrite(MDUDividerStateRegister.MDUDividerStateRegister.actual_next view)/MDUDividerStateRegister.MDUDividerStateRegister.driver_body RFWriteCone.RFWriteCone.value_mux.
   cbn[LoFirrtl.type_of_fexpr]. rewrite NextType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Reset ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NextWord.
   destruct s as[|[|[|[|[|s]]]]];try discriminate Bound;destruct reset,valid,terminal;reflexivity. }
 exists valid,terminal,reset. exact(conj Valid(conj Terminal(conj Reset(conj Ready(conj Out(conj Next NewWord)))))).
Qed.
Print Assumptions actual_equations.
Print Assumptions terminal_bit.
Print Assumptions actual_control.
End MDUDividerControlActual.
