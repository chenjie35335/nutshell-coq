From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require DUTPMPHoldBindings TypeFlowCertificates.
Module DUTPMPFieldTypeSound.
Module B:=DUTPMPHoldBindings.DUTPMPHoldBindings.
Module T:=TypeFlowCertificates.
Theorem fields_sound(actual:TE.env):
 T.frontier_type_facts actual B.frontier ->
 List.Forall(T.type_node_equation actual)B.type_nodes ->
 forall id,List.In id(map fst B.fields)->TE.vtyp id actual=Fuint 64.
Proof.
 move=>Front Types.
 exact(@T.checked_type_targets_sound B.frontier B.type_nodes(map fst B.fields)(Fuint 64)actual Front Types B.canonical_fields).
Qed.
End DUTPMPFieldTypeSound.
