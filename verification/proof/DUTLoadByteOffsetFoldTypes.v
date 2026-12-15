From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates.
From NutProof Require DUTLoadResultRouteTypes.
Module DUTLoadByteOffsetFoldTypes.


Definition targets:seq VarOrder.T:=[::45388%num;45386%num;45384%num;45382%num;45380%num;45378%num;45361%num;45346%num].
Lemma certificate:check_type_targets targets(Fuint 64)(propagate_node_types NutProof.DUTLoadResultRouteTypes.DUTLoadResultRouteTypes.nodes(frontier_type_table NutProof.DUTLoadResultRouteTypes.DUTLoadResultRouteTypes.frontiers_table))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem actual_type choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLoadResultRouteTypes.DUTLoadResultRouteTypes.frontiers_table NutProof.DUTLoadResultRouteTypes.DUTLoadResultRouteTypes.nodes targets(Fuint 64)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(NutProof.DUTLoadResultRouteTypes.DUTLoadResultRouteTypes.frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))NutProof.DUTLoadResultRouteTypes.DUTLoadResultRouteTypes.nodes(NutProof.DUTLoadResultRouteTypes.DUTLoadResultRouteTypes.equations choices phase previous inputs states view)).
 - exact certificate.
Qed.
End DUTLoadByteOffsetFoldTypes.
