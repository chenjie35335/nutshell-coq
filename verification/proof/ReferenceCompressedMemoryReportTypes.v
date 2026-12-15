From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import TypeFlowCertificates.
From NutProof Require ReferenceMemoryAddressTypes.
Module ReferenceCompressedMemoryReportTypes.
Definition targets64:seq VarOrder.T:=[::15121%num;15117%num;15116%num;15118%num;15120%num;15122%num;23910%num;23911%num;23981%num;23982%num;24270%num;24271%num;24319%num;24320%num;24553%num;24554%num;24590%num;24591%num;24844%num;24845%num;24891%num;24892%num;26849%num;26850%num;26920%num;26921%num;27233%num;27234%num;27281%num;27282%num;27566%num;27567%num;27602%num;27603%num;27856%num;27857%num;27902%num;27903%num].
Lemma certificate64:check_type_targets targets64(Fuint 64)(propagate_node_types ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.nodes(frontier_type_table ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma node64 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(checked_type_targets_sound ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontier ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.nodes targets64(Fuint 64)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.frontiers view)(ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.type_equations view)certificate64 id). Qed.
Print Assumptions node64.
End ReferenceCompressedMemoryReportTypes.
