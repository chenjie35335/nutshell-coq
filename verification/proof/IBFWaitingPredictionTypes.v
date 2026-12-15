From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IBFBranchIndexSequentialTypes ActualSelectedNodeEquations TypeFlowCertificates ActualFlatEdgeView ActualRegisterLane.
Module IBFWaitingPredictionTypes.



Definition targets:seq VarOrder.T:=[::51286%num;51383%num;51384%num;51371%num;51372%num;51356%num;51357%num;51340%num;51331%num;51298%num].
Lemma certificate:TypeFlowCertificates.check_type_targets targets(Fuint 39)(TypeFlowCertificates.propagate_node_types NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes(TypeFlowCertificates.frontier_type_table NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem field_type{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
Proof.
 move=>Member. apply(TypeFlowCertificates.checked_type_targets_sound NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes targets(Fuint 39)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=>[key typ]InFront. exact(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier_type view key typ InFront).
 - apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   exact(ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_tags NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_pending).
 - exact certificate.
 - exact Member.
Qed.
Print Assumptions field_type.
End IBFWaitingPredictionTypes.
