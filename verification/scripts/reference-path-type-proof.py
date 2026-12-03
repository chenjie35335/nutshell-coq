#!/usr/bin/env python3
"""Emit actual node/frontier data for the Coq-checked type-flow certificate."""
import hashlib,json
from pathlib import Path
root=Path(__file__).resolve().parents[1]
deps=json.loads((root/'reports/reference-add-path-type-dependencies.json').read_text())
all_targets=json.loads((root/'reports/reference-add-path-type-targets.json').read_text())['targets']
targets=[identifier for identifier in all_targets if identifier!=33904]
assert 33904 in all_targets
assert not deps['unresolved_frontier']
fields=[(key,*deps['frontier_declared_types'][str(key)]) for key in deps['frontier']]
nodes=[row['position'] for row in deps['nodes']]
model=(root/'proof/NutCoreModel.v').read_bytes()
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates.
(* Exact model SHA256 MODELHASH. This is a type constraint certificate. Every
   dependency/readiness/type operation below is re-evaluated in Coq; Python
   node order and frontier selection are not trusted premises. *)
Definition reference_add_type_frontier : seq (VarOrder.T * fgtyp) := [::FIELDS].
Definition reference_add_type_nodes : seq (fstmt VarOrder.T) := [::NODES].
Definition reference_add_type_targets : seq VarOrder.T := [::TARGETS].
Definition reference_add_wide_targets : seq VarOrder.T := [::33904%num].
Lemma reference_add_wide_type_certificate :
 check_type_targets reference_add_wide_targets (Fuint 65)
 (propagate_node_types reference_add_type_nodes (frontier_type_table reference_add_type_frontier)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_add_type_flow_certificate :
 check_type_targets reference_add_type_targets (Fuint 64)
 (propagate_node_types reference_add_type_nodes (frontier_type_table reference_add_type_frontier)) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem reference_add_types_from_type_equations actual :
 frontier_type_facts actual reference_add_type_frontier ->
 List.Forall (type_node_equation actual) reference_add_type_nodes ->
 forall identifier, List.In identifier reference_add_type_targets -> TE.vtyp identifier actual = Fuint 64.
Proof.
 move=> Frontiers Equations identifier Member.
 exact (checked_type_targets_sound reference_add_type_frontier reference_add_type_nodes
 reference_add_type_targets (Fuint 64) actual Frontiers Equations reference_add_type_flow_certificate identifier Member).
Qed.
Theorem reference_add_types_from_formal_node_equations choices phase path actual store :
 frontier_type_facts actual reference_add_type_frontier ->
 List.Forall (fun statement => match statement with
 | Snode sink body => TFN.final_node_equation choices phase path actual store sink body | _ => False end)
 reference_add_type_nodes ->
 forall identifier, List.In identifier reference_add_type_targets -> TE.vtyp identifier actual = Fuint 64.
Proof.
 move=> Frontiers Equations.
 apply reference_add_types_from_type_equations; [exact Frontiers|].
 exact (formal_node_equations_give_type_equations choices phase path actual store reference_add_type_nodes Equations).
Qed.
Theorem reference_add_carry65_from_formal_node_equations choices phase path actual store :
 frontier_type_facts actual reference_add_type_frontier ->
 List.Forall (fun statement => match statement with
 | Snode sink body => TFN.final_node_equation choices phase path actual store sink body | _ => False end)
 reference_add_type_nodes -> TE.vtyp (33904%num) actual = Fuint 65.
Proof.
 move=> Frontiers Equations.
 apply (checked_type_targets_sound reference_add_type_frontier reference_add_type_nodes
 reference_add_wide_targets (Fuint 65) actual Frontiers
 (formal_node_equations_give_type_equations choices phase path actual store reference_add_type_nodes Equations)
 reference_add_wide_type_certificate (33904%num)).
 left. reflexivity.
Qed.
Print Assumptions reference_add_type_flow_certificate.
Print Assumptions reference_add_carry65_from_formal_node_equations.
Print Assumptions reference_add_types_from_formal_node_equations.
'''.replace('MODELHASH',hashlib.sha256(model).hexdigest()).replace('FIELDS',';'.join(f'(({key}%num),{kind} {width})' for key,kind,width in fields)).replace('NODES',';'.join(f'lo_module_0_stmt_{i}' for i in nodes)).replace('TARGETS',';'.join(f'{i}%num' for i in targets))
(root/'proof/ReferenceAddPathTypes.v').write_text(s)
print(json.dumps(dict(nodes=len(nodes),frontier=len(fields),targets=len(targets))))
