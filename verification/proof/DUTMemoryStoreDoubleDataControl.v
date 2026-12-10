From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require DUTMemoryReportDataZeroOpaqueBindings DUTMemoryReportDataZeroSelected ValueFlowCertificates.
Module DUTMemoryStoreDoubleDataControl.
Definition targets:seq(VarOrder.T*bits):=[::(44911%num,[::true]);(45457%num,[::false]);(45455%num,[::false]);(45453%num,[::false]);(45451%num,[::true])].
Definition frontier:seq(VarOrder.T*(fgtyp*bits)):=[::(44938%num,(Fuint 3,zeros 3));(45253%num,(Fuint 2,[::true;true]))].
Definition nodes:=List.filter(fun st:LoCircuit.LoCircuit.stmt=>match st with Snode id _=>has(fun kv=>id==kv.1)targets|_=>false end)DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.nodes.
Lemma certificate:all(fun kv=>ValueFlowCertificates.ValueFlowCertificates.check_value_target kv.1 kv.2(ValueFlowCertificates.ValueFlowCertificates.run_value_flow frontier nodes))targets=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. unfold nodes. exact(DUTMemoryReportDataZeroSelected.DUTMemoryReportDataZeroSelected.filtered_forall _ _ _ _(DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.equations view)). Qed.
Lemma frontiers:
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 45253%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;true] ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)frontier.
Proof.
 move=> Idle Size. unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
 constructor;first exact(conj(DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.field_type view 44938%num(Fuint 3)ltac:(cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto))Idle).
 constructor;first exact(conj(DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.field_type view 45253%num(Fuint 2)ltac:(cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto))Size).
 constructor.
Qed.
Local Opaque nodes frontier ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowCertificates.ValueFlowCertificates.check_value_target.
Theorem guard_value id word:
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 45253%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;true] ->
 List.In(id,word)targets ->Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=word.
Proof.
 move=> Idle Size Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ certificate Member.
 exact(ValueFlowCertificates.ValueFlowCertificates.checked_value_target_sound frontier nodes id word choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontiers Idle Size)equations Check).
Qed.
End Actual.
Print Assumptions guard_value.
End DUTMemoryStoreDoubleDataControl.
