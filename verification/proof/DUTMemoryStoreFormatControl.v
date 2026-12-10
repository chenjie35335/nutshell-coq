From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require DUTMemoryReportDataZeroOpaqueBindings DUTMemoryReportDataZeroSelected ValueFlowCertificates.
Module DUTMemoryStoreFormatControl.
Definition targets(a b:bool):seq(VarOrder.T*bits):=[::(44911%num,[::true]);(45457%num,[::~~a && ~~b]);(45455%num,[::a && ~~b]);(45453%num,[::~~a && b]);(45451%num,[::a && b])].
Definition frontier(a b:bool):seq(VarOrder.T*(fgtyp*bits)):=[::(44938%num,(Fuint 3,zeros 3));(45253%num,(Fuint 2,[::a;b]))].
Definition nodes:=List.filter(fun st:LoCircuit.LoCircuit.stmt=>match st with Snode id _=>has(fun kv=>id==kv.1)(targets false false)|_=>false end)DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.nodes.
Lemma certificate a b:all(fun kv=>ValueFlowCertificates.ValueFlowCertificates.check_value_target kv.1 kv.2(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier a b)nodes))(targets a b)=true.
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. unfold nodes. exact(DUTMemoryReportDataZeroSelected.DUTMemoryReportDataZeroSelected.filtered_forall _ _ _ _(DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.equations view)). Qed.
Lemma frontiers a b:
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 45253%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b] ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier a b).
Proof.
 move=> Idle Size. unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
 constructor;first exact(conj(DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.field_type view 44938%num(Fuint 3)ltac:(cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto))Idle).
 constructor;first exact(conj(DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.field_type view 45253%num(Fuint 2)ltac:(cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto))Size).
 constructor.
Qed.
Local Opaque nodes frontier ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowCertificates.ValueFlowCertificates.check_value_target.
Theorem guard_value a b id word:
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 45253%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b] ->
 List.In(id,word)(targets a b) ->Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=word.
Proof.
 move=> Idle Size Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate a b)Member.
 exact(ValueFlowCertificates.ValueFlowCertificates.checked_value_target_sound (frontier a b)nodes id word choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontiers a b Idle Size)equations Check).
Qed.
End Actual.
Print Assumptions guard_value.
End DUTMemoryStoreFormatControl.
