From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceDIVWActualBindings ReferenceRFIndexedRead TypeFlowCertificates.
Module ReferenceDIVWActualTypes.



Definition frontier:seq(VarOrder.T*fgtyp):=[::(20102%num,Fuint 64);(22466%num,Fuint 64)].
Definition table:=TypeFlowCertificates.propagate_node_types NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.statements(TypeFlowCertificates.frontier_type_table frontier).
Definition targets64:seq VarOrder.T:=[::22749%num;22748%num;22724%num;22723%num].
Definition targets1:seq VarOrder.T:=[::22731%num;22738%num;22737%num;22734%num;22728%num;22727%num].
Definition targets32:seq VarOrder.T:=[::22742%num;22740%num;22732%num;22744%num;22741%num;22739%num;22729%num;22725%num;22726%num;22730%num;22736%num;22733%num].
Lemma checked32:TypeFlowCertificates.check_type_targets targets32(Fuint 32)table=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked64:TypeFlowCertificates.check_type_targets targets64(Fuint 64)table=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked1:TypeFlowCertificates.check_type_targets targets1(Fuint 1)table=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.statements TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontier_types:List.Forall(fun kv=>TE.vtyp kv.1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=kv.2)frontier.
Proof.
 unfold frontier. repeat(apply List.Forall_cons;[apply ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type;vm_compute;tauto|]). constructor.
Qed.
Lemma actual_types:List.Forall(TypeFlowCertificates.type_node_equation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.statements.
Proof.
 apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.source_nodes Member.
 have Pending:=NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.pending st Member.
 destruct st;try discriminate Tag. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type64 id:List.In id targets64 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have Check:=checked64. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.statements targets64(Fuint 64)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
Lemma type1 id:List.In id targets1 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. have Check:=checked1. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.statements targets1(Fuint 1)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
Lemma type32 id:List.In id targets32 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 move=>Member. have Check:=checked32. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.statements targets32(Fuint 32)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
End Actual.
Print Assumptions type32.
Print Assumptions type64.
Print Assumptions type1.
End ReferenceDIVWActualTypes.
