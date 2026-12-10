From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import DUTRVCImmediatePriorityNodes TypeFlowCertificates.
Module DUTRVCImmediatePriorityTypes.
Definition nodes := List.rev DUTRVCImmediatePriorityNodes.DUTRVCImmediatePriorityNodes.all_nodes.
Definition targets : seq VarOrder.T := [::50078%num;48693%num].
Lemma certificate : check_type_targets targets (Fuint 5) (propagate_node_types nodes (frontier_type_table [::]))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (type_node_equation (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) nodes.
Proof.
 apply (formal_node_equations_give_type_equations choices phase [::] _ (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. intros st Member.
 have All:=DUTRVCImmediatePriorityNodes.DUTRVCImmediatePriorityNodes.node_equations view.
 apply (proj1 (List.Forall_forall _ _) All).
 unfold nodes in Member.
 exact (proj2 (List.in_rev _ _) Member).
Qed.
Theorem actual_tag_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 TE.vtyp (if second then (48693%num) else (50078%num)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 apply (checked_type_targets_sound [::] nodes targets (Fuint 5) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - exact (equations view).
 - exact certificate.
 - destruct second; unfold targets; [right; left | left]; reflexivity.
Qed.
Print Assumptions actual_tag_type.
End DUTRVCImmediatePriorityTypes.
