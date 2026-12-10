From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates ReferenceAddPathTypeMembers OriginalX0Assertion ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTMemoryReportDataZeroOpaqueBindings ValueFlowCertificates ImmediatePayloadNodeSemantics.
Module DUTMemoryReportDataZeroSelected.
Definition frontier(fallback:bits)(a b:bool):seq(VarOrder.T*(fgtyp*bits)) := [::(7572%num,(Fuint 64,zeros 64));(44938%num,(Fuint 3,zeros 3));(45023%num,(Fuint 64,fallback));(45253%num,(Fuint 2,[::a;b]))].
Definition data_nodes:=List.filter(fun st:LoCircuit.LoCircuit.stmt=>match st with Snode id _=>id!=45254%num|_=>true end)DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.nodes.
Lemma certificate fallback a b:ValueFlowCertificates.ValueFlowCertificates.check_value_target 95%num(zeros 64)(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier fallback a b)data_nodes)=true.
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Lemma two_bits (word:bits):size word= 2 ->exists a b,word=[::a;b].
Proof. destruct word as[|a[|b[|c rest]]];cbn;move=> Size;try discriminate. exists a,b. reflexivity. Qed.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Lemma filtered_forall (A:Type)(P:A->Prop)(test:A->bool) xs:
 List.Forall P xs ->List.Forall P(List.filter test xs).
Proof.
 move=> Facts. induction Facts as[|x xs Head Facts IH].
 - constructor.
 - cbn[List.filter]. destruct(test x).
   + constructor;[exact Head|exact IH].
   + exact IH.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma data_equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))data_nodes.
Proof.
 unfold data_nodes.
 exact(filtered_forall _ _ _ _(DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.equations view)).
Qed.
Lemma partial_word:exists a b,Store.acc 45253%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b].
Proof.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45253%num(@Eprim_unop VarOrder.T(Uextr 1 0)(@Eref VarOrder.T 44954%num))ltac:(apply DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.statement_pending;cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.statements List.In];tauto).
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45253%num 44954%num 1 0 Node.
 apply two_bits. rewrite Value size_extract. reflexivity.
Qed.
Lemma frontier_ready a b:
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 7572%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 45253%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b] ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier(Store.acc 45023%num(ActualRegisterLane.ActualRegisterLane.lane_store view))a b).
Proof.
 move=> Idle Operand Word. unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
 constructor;first exact(conj(DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.field_type view 7572%num(Fuint 64)ltac:(cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto))Operand).
 constructor;first exact(conj(DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.field_type view 44938%num(Fuint 3)ltac:(cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto))Idle).
 constructor;first exact(conj(DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.field_type view 45023%num(Fuint 64)ltac:(cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto))Logic.eq_refl).
 constructor;first exact(conj(DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.field_type view 45253%num(Fuint 2)ltac:(cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto))Word).
 constructor.
Qed.
Local Opaque frontier data_nodes ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowCertificates.ValueFlowCertificates.check_value_target.
Theorem idle_zero_operand_data:
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 7572%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 95%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=> Idle Operand. have[a[b Word]]:=partial_word.
 exact(ValueFlowCertificates.ValueFlowCertificates.checked_value_target_sound
 (frontier(Store.acc 45023%num(ActualRegisterLane.ActualRegisterLane.lane_store view))a b)data_nodes 95%num(zeros 64)choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (frontier_ready a b Idle Operand Word)data_equations(certificate _ a b)).
Qed.
End Actual.
Print Assumptions idle_zero_operand_data.
End DUTMemoryReportDataZeroSelected.
