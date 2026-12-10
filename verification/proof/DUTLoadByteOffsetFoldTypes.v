From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates.
From NutProof Require DUTLoadResultRouteTypes.
Module DUTLoadByteOffsetFoldTypes.
Module T:=DUTLoadResultRouteTypes.DUTLoadResultRouteTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Definition targets:seq VarOrder.T:=[::45388%num;45386%num;45384%num;45382%num;45380%num;45378%num;45361%num;45346%num].
Lemma certificate:check_type_targets targets(Fuint 64)(propagate_node_types T.nodes(frontier_type_table T.frontiers_table))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem actual_type choices phase previous inputs states(view:V.edge_view choices phase previous inputs states)id:
 List.In id targets ->TE.vtyp id(V.view_types view)=Fuint 64.
Proof.
 apply(checked_type_targets_sound T.frontiers_table T.nodes targets(Fuint 64)(V.view_types view)).
 - exact(T.frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase[::](V.view_types view)(V.C.current_values(V.view_state view))T.nodes(T.equations choices phase previous inputs states view)).
 - exact certificate.
Qed.
End DUTLoadByteOffsetFoldTypes.
