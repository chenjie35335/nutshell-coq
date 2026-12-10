From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IBFFragmentControlTypes ActualSelectedNodeEquations TypeFlowCertificates ActualFlatEdgeView ActualRegisterLane.
Module IBFWaitingConsumeTypes.
Module B:=IBFFragmentControlTypes.IBFFragmentControlTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Definition targets:seq VarOrder.T:=[::51381%num;51373%num;51374%num;51358%num;51359%num;51341%num;51318%num;51316%num;51317%num;51315%num;51314%num;51313%num;51312%num;51302%num;46317%num;46318%num;46226%num;46490%num;51334%num].
Lemma certificate:TypeFlowCertificates.check_type_targets targets(Fuint 1)(TypeFlowCertificates.propagate_node_types B.nodes(TypeFlowCertificates.frontier_type_table B.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Theorem field_type{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)id:
 List.In id targets ->TE.vtyp id(V.view_types view)=Fuint 1.
Proof.
 move=>Member. apply(TypeFlowCertificates.checked_type_targets_sound B.frontier B.nodes targets(Fuint 1)(V.view_types view)).
 - apply List.Forall_forall. move=>[key typ]InFront. exact(B.frontier_type view key typ InFront).
 - apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](V.view_types view)(A.lane_store view)).
   exact(ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.nodes B.node_tags B.nodes_pending).
 - exact certificate.
 - exact Member.
Qed.
End IBFWaitingConsumeTypes.
