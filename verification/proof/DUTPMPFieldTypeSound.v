From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require DUTPMPHoldBindings TypeFlowCertificates.
Module DUTPMPFieldTypeSound.


Theorem fields_sound(actual:TE.env):
 NutProof.TypeFlowCertificates.frontier_type_facts actual NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.frontier ->
 List.Forall(NutProof.TypeFlowCertificates.type_node_equation actual)NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.type_nodes ->
 forall id,List.In id(map fst NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.fields)->TE.vtyp id actual=Fuint 64.
Proof.
 move=>Front Types.
 exact(@NutProof.TypeFlowCertificates.checked_type_targets_sound NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.frontier NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.type_nodes(map fst NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.fields)(Fuint 64)actual Front Types NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.canonical_fields).
Qed.
End DUTPMPFieldTypeSound.
