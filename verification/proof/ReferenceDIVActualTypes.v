From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceDIVActualBindings ReferenceRFIndexedRead TypeFlowCertificates.
Module ReferenceDIVActualTypes.



Definition frontier:seq(VarOrder.T*fgtyp):=[::(20102%num,Fuint 64);(22466%num,Fuint 64)].
Definition table:=TypeFlowCertificates.propagate_node_types NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.statements(TypeFlowCertificates.frontier_type_table frontier).
Definition targets64:seq VarOrder.T:=[::23168%num;23166%num;23180%num;23177%num;23178%num;23175%num;23176%num;23172%num;23169%num;23165%num;23164%num;23163%num].
Definition targets1:seq VarOrder.T:=[::23167%num;23174%num;23173%num;23170%num].
Lemma checked64:TypeFlowCertificates.check_type_targets targets64(Fuint 64)table=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked1:TypeFlowCertificates.check_type_targets targets1(Fuint 1)table=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.statements TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontier_types:List.Forall(fun kv=>TE.vtyp kv.1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=kv.2)frontier.
Proof.
 unfold frontier. repeat(apply List.Forall_cons;[apply ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type;vm_compute;tauto|]). constructor.
Qed.
Lemma actual_types:List.Forall(TypeFlowCertificates.type_node_equation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.statements.
Proof.
 apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.source_nodes Member.
 have Pending:=NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.pending st Member.
 destruct st;try discriminate Tag. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type64 id:List.In id targets64 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have Check:=checked64. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.statements targets64(Fuint 64)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
Lemma type1 id:List.In id targets1 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. have Check:=checked1. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.statements targets1(Fuint 1)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
End Actual.
Print Assumptions type64.
Print Assumptions type1.
End ReferenceDIVActualTypes.
