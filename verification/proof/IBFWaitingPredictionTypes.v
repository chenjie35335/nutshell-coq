From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IBFBranchIndexSequentialTypes ActualSelectedNodeEquations TypeFlowCertificates ActualFlatEdgeView ActualRegisterLane.
Module IBFWaitingPredictionTypes.
Module B:=IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Definition targets:seq VarOrder.T:=[::51286%num;51383%num;51384%num;51371%num;51372%num;51356%num;51357%num;51340%num;51331%num;51298%num].
Lemma certificate:TypeFlowCertificates.check_type_targets targets(Fuint 39)(TypeFlowCertificates.propagate_node_types B.nodes(TypeFlowCertificates.frontier_type_table B.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem field_type{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)id:
 List.In id targets ->TE.vtyp id(V.view_types view)=Fuint 39.
Proof.
 move=>Member. apply(TypeFlowCertificates.checked_type_targets_sound B.frontier B.nodes targets(Fuint 39)(V.view_types view)).
 - apply List.Forall_forall. move=>[key typ]InFront. exact(B.frontier_type view key typ InFront).
 - apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](V.view_types view)(A.lane_store view)).
   exact(ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.nodes B.node_tags B.node_pending).
 - exact certificate.
 - exact Member.
Qed.
Print Assumptions field_type.
End IBFWaitingPredictionTypes.
