From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import TypeFlowCertificates.
From NutProof Require DUTMemoryReportDataZeroOpaqueBindings.
Module DUTMemoryStoreDoubleDataTypes.
Definition targets64:seq VarOrder.T:=[::45456%num;45454%num;45452%num;45450%num;45449%num;45447%num;45445%num;45448%num;45446%num;45262%num].
Lemma certificate:check_type_targets targets64(Fuint 64)(propagate_node_types DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.type_nodes(frontier_type_table DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.type_frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env propagate_node_types frontier_type_table.
Theorem node64 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> Member.
 apply(checked_type_targets_sound DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.type_frontier DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.type_nodes targets64(Fuint 64)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - unfold frontier_type_facts,DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.type_frontier.
   repeat(apply List.Forall_cons;[apply DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.declared_field_type;cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.declared_fields List.In];tauto|]);constructor.
 - apply(formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
   apply List.Forall_forall. move=> st SM.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.type_tags SM.
   have Pending:=DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.type_member st SM.
   destruct st;try discriminate Tag. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
 - exact certificate.
 - exact Member.
Qed.
Print Assumptions node64.
End DUTMemoryStoreDoubleDataTypes.
