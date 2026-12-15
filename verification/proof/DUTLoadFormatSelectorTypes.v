From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates.
From NutProof Require DUTLoadResultRouteTypes.
Module DUTLoadFormatSelectorTypes.


Definition targets:seq VarOrder.T:=[::45343%num;45341%num;45339%num;45337%num;45335%num;45333%num;45332%num;45331%num;45329%num;45327%num;45325%num;45323%num;45330%num;45328%num;45326%num;45324%num;45305%num].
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
End DUTLoadFormatSelectorTypes.
