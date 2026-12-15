From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import TypeFlowCertificates.
From NutProof Require ReferenceMemoryAddressTypes.
Module ReferenceMemoryOrdinaryLoadsAddressTypes.

Definition targets64:seq VarOrder.T:=[::15121%num;15122%num;23896%num;24270%num;24271%num;24844%num;24845%num;27233%num;27234%num;27856%num;27857%num;28414%num;28415%num;28771%num;28772%num;28839%num;28840%num;28865%num;28866%num;29055%num;31088%num;31089%num;31156%num;31157%num;31182%num;31183%num;31372%num;31441%num;31442%num;31486%num;31487%num;31676%num;31749%num;31750%num;31817%num;31818%num;31846%num;31847%num;32036%num;32108%num;32109%num;32176%num;32177%num;32205%num;32206%num;32395%num;32466%num;32519%num;32520%num;32548%num;32549%num;32738%num].
Lemma certificate64:check_type_targets targets64(Fuint 64)(propagate_node_types NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.nodes(frontier_type_table NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma node64 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(checked_type_targets_sound NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontier NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.nodes targets64(Fuint 64)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontiers view)(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.type_equations view)certificate64 id). Qed.
Print Assumptions node64.
End ReferenceMemoryOrdinaryLoadsAddressTypes.
