From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceREMWActualBindings ReferenceRFIndexedRead TypeFlowCertificates.
Module ReferenceREMWActualTypes.



Definition frontier:seq(VarOrder.T*fgtyp):=[::(20102%num,Fuint 64);(22466%num,Fuint 64)].
Definition table:=TypeFlowCertificates.propagate_node_types NutProof.ReferenceREMWActualBindings.ReferenceREMWActualBindings.statements(TypeFlowCertificates.frontier_type_table frontier).
Definition targets64:seq VarOrder.T:=[::22563%num;22562%num;22542%num;22541%num].
Definition targets1:seq VarOrder.T:=[::22549%num;22553%num;22552%num;22551%num;22546%num;22545%num].
Definition targets32:seq VarOrder.T:=[::22548%num;22555%num;22550%num;22558%num;22556%num;22554%num;22547%num;22543%num;22544%num].
Lemma checked32:TypeFlowCertificates.check_type_targets targets32(Fuint 32)table=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked64:TypeFlowCertificates.check_type_targets targets64(Fuint 64)table=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked1:TypeFlowCertificates.check_type_targets targets1(Fuint 1)table=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutProof.ReferenceREMWActualBindings.ReferenceREMWActualBindings.statements TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontier_types:List.Forall(fun kv=>TE.vtyp kv.1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=kv.2)frontier.
Proof.
 unfold frontier. repeat(apply List.Forall_cons;[apply ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type;vm_compute;tauto|]). constructor.
Qed.
Lemma actual_types:List.Forall(TypeFlowCertificates.type_node_equation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))NutProof.ReferenceREMWActualBindings.ReferenceREMWActualBindings.statements.
Proof.
 apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceREMWActualBindings.ReferenceREMWActualBindings.source_nodes Member.
 have Pending:=NutProof.ReferenceREMWActualBindings.ReferenceREMWActualBindings.pending st Member.
 destruct st;try discriminate Tag. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type64 id:List.In id targets64 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have Check:=checked64. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier NutProof.ReferenceREMWActualBindings.ReferenceREMWActualBindings.statements targets64(Fuint 64)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
Lemma type1 id:List.In id targets1 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. have Check:=checked1. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier NutProof.ReferenceREMWActualBindings.ReferenceREMWActualBindings.statements targets1(Fuint 1)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
Lemma type32 id:List.In id targets32 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 move=>Member. have Check:=checked32. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier NutProof.ReferenceREMWActualBindings.ReferenceREMWActualBindings.statements targets32(Fuint 32)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
End Actual.
Print Assumptions type32.
Print Assumptions type64.
Print Assumptions type1.
End ReferenceREMWActualTypes.
