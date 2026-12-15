From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import OriginalX0Assertion LoTypedNodeWidth.
From NutProof Require ReferenceMemoryAddressTypes ReferenceMemoryAddressStoreDouble ReferenceMemoryAddressArithmetic ReferenceMemoryStoreDoubleDataFacts.
From NutProof Require Import TypeFlowCertificates.
Module ReferenceMemoryAddressStoresTypes.

Definition targets64:seq VarOrder.T:=[::31015%num;30791%num;30542%num;30833%num;30832%num;30590%num;30589%num;30609%num;30608%num;30341%num;30340%num;30360%num;30359%num].
Lemma certificate64:check_type_targets targets64(Fuint 64)(propagate_node_types NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.nodes(frontier_type_table NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque propagate_node_types frontier_type_table NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.nodes NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontier.
Lemma node64 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(checked_type_targets_sound NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontier NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.nodes targets64(Fuint 64)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontiers view)(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.type_equations view)certificate64 id). Qed.
Print Assumptions node64.
End ReferenceMemoryAddressStoresTypes.
