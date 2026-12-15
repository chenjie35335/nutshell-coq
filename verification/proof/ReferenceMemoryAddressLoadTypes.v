From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import TypeFlowCertificates.
From NutProof Require ReferenceMemoryAddressTypes.
Module ReferenceMemoryAddressLoadTypes.

Definition targets64:seq VarOrder.T:=[::28509%num;28510%num;28483%num;28482%num;28699%num].
Lemma certificate64:check_type_targets targets64(Fuint 64)(propagate_node_types NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.nodes(frontier_type_table NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma node64 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(checked_type_targets_sound NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontier NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.nodes targets64(Fuint 64)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontiers view)(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.type_equations view)certificate64 id). Qed.
Print Assumptions node64.
End ReferenceMemoryAddressLoadTypes.
