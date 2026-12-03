#!/usr/bin/env python3
from pathlib import Path
import json
v=Path(__file__).resolve().parents[1];r=json.loads((v/'reports/dut-issue-control-bindings.json').read_text());lanes=r['lanes']
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTIssueControlBindings DUTIssueControlTypes ALUWritebackPipelineContracts.
Module DUTIssueControlContract.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module B := DUTIssueControlBindings.DUTIssueControlBindings.
Module C := LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac imember := cbn[B.control_equation_statements List.In];tauto.
Lemma issue_type {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) identifier width :
 List.In(identifier,Fuint width) dut_issue_control_type_frontier -> TE.vtyp identifier (V.view_types view)=Fuint width.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _) (dut_issue_control_types_in_view choices phase previous inputs states view) (identifier,Fuint width) Member). Qed.
Ltac itype := apply issue_type;cbn[dut_issue_control_type_frontier List.In];tauto.
Lemma issue_reference {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) sink source width :
 List.In(@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) B.control_equation_statements ->
 List.In(sink,Fuint width) dut_issue_control_type_frontier ->
 Store.acc sink (L.lane_store view)=C.fit(Fuint width)(Store.acc source(L.lane_store view)).
Proof. move=> Member Typ. apply(L.lane_reference_connection view sink source width);[exact(B.control_equation_pending _ Member)|exact(issue_type view _ _ Typ)]. Qed.
Ltac iref := apply issue_reference;[imember|cbn[dut_issue_control_type_frontier List.In];tauto].
'''
for lane in lanes:
 n,i,w,node,src=lane['name'],lane['id'],lane['width'],lane['node'],lane['source']
 s+=f'''Lemma capture_{n} {{choices phase previous inputs states}} (view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store view))=false ->
 Store.acc ({i}%num)(C.next_registers(V.view_state view))=C.fit(Fuint {w})(Store.acc ({src}%num)(L.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp ({i}%num)(V.view_types view)=Fuint {w} by itype.
 have SourceType : TE.vtyp ({src}%num)(V.view_types view)=Fuint {w} by itype.
 have Node : List.In(@Snode VarOrder.T ({node}%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T ({src}%num))(@Eref VarOrder.T ({i}%num))))(C.pending lo_module_0_stmts).
 {{apply B.control_equation_pending.imember.}}
 exact(L.lane_enabled_capture view ({i}%num) {w} (1298%num) ({node}%num) (8324%num) ({src}%num)
 B.{n}_decl_prefix B.{n}_decl_suffix B.{n}_drive_prefix B.{n}_drive_suffix B.{n}_decl_split B.{n}_drive_split B.{n}_reg_member B.{n}_decl_before B.{n}_decl_after B.{n}_drive_after Node RegisterType SourceType Enable).
Qed.
'''
obs={'func':41617,'fu':7967,'dest':7962,'wen':7963}
for lane in lanes:
 n,i,w=lane['name'],lane['id'],lane['width'];target=obs[n]
 s+=f'''Lemma observed_{n} {{choices phase previous inputs states}} (view:V.edge_view choices phase previous inputs states) :
 Store.acc ({target}%num)(L.lane_store view)=C.fit(Fuint {w})(Store.acc ({i}%num)(L.lane_store view)).
Proof.
'''
 if n=='func':s+=''' have First : Store.acc (7966%num)(L.lane_store view)=C.fit(Fuint 7)(Store.acc (7594%num)(L.lane_store view)) by iref.
 have Second : Store.acc (41617%num)(L.lane_store view)=C.fit(Fuint 7)(Store.acc (7966%num)(L.lane_store view)) by iref.
 by rewrite Second First ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
'''
 else:s+=' iref.\n'
 s+='Qed.\n'
s+='''Theorem issue_controls_two_views choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)
 (after:V.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store before))=false ->
'''+ ' /\\\n'.join(f'Store.acc ({obs[l["name"]]}%num)(L.lane_store after)=C.fit(Fuint {l["width"]})(Store.acc ({l["source"]}%num)(L.lane_store before))'for l in lanes)+'.\nProof.\n move=> Enable.\n'
for l in lanes:
 n,i,w=l['name'],l['id'],l['width']
 s+=f''' have Carry_{n}:=L.lane_current_carry after ({i}%num) {w} (1298%num) B.{n}_decl_prefix B.{n}_decl_suffix (V.view_state before)(V.view_root before) B.{n}_decl_split B.{n}_decl_after B.{n}_pending_frame.
 have Next_{n}:=capture_{n} before Enable.
'''
s+=' repeat split.\n'
for l in lanes:
 n=l['name'];s+=f'- by rewrite observed_{n} Carry_{n} Next_{n} ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.\n'
s+='''Qed.
Print Assumptions issue_controls_two_views.
End DUTIssueControlContract.
'''
s=s.replace('pending.imember','pending. imember').replace('.}', '. }')
(v/'proof/DUTIssueControlContract.v').write_text(s)
