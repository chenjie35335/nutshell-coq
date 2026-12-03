#!/usr/bin/env python3
from pathlib import Path
import re
v=Path(__file__).resolve().parents[1];model=(v/'proof/NutCoreModel.v').read_text();connections={}
for p,i,source in re.findall(r'^Definition lo_module_0_stmt_(\d+).*? := \(@Sfcnct VarOrder.T \((\d+)%num\) \(@Eref VarOrder.T \((\d+)%num\)\)\)\.$',model,re.M):connections[int(i)]=(int(p),int(source))
lanes=[('func',8336,7,64),('fu',8337,3,0),('dest',8332,5,1),('wen',8333,1,1),('instr',8378,64,3211443)];paths=[]
for name,target,w,num in lanes:
 path=[];i=target
 while i in connections:
  p,source=connections[i];path.append((p,i,source));i=source
 paths.append((name,target,w,num,list(reversed(path)),i))
ss=[p for _,_,_,_,path,_ in paths for p,_,_ in path]
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView ActualRegisterLane DUTQueueIssueTypes.
Module QueueIssueWire.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Definition issue_connections : seq C.stmt := [::'''+ ';'.join('lo_module_0_stmt_'+str(p)for p in ss)+'].\n'
s+='Definition issue_positions : seq(nat*nat) := [::'+ ';'.join(f'({p//128},{p%128})'for p in ss)+'].\n'
s+='''Lemma issue_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) issue_positions=issue_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma issue_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) issue_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma issue_connection_member st : List.In st issue_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <-issue_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos issue_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma issue_connection_filter : all(fun st=>match st with Sfcnct id _=>~~(id \\in C.reg_ids lo_module_0_stmts)|_=>false end)issue_connections=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma issue_connection_pending sink body : List.In(@Sfcnct VarOrder.T sink body)issue_connections -> List.In(@Sfcnct VarOrder.T sink body)(C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold C.pending. apply List.filter_In. split;first exact(issue_connection_member _ Member).
 exact(TFN.all_list_member _ _ _ _ issue_connection_filter Member).
Qed.
Lemma issue_wire_type {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) id width :
 List.In(id,Fuint width)queue_issue_type_frontier -> TE.vtyp id(V.view_types view)=Fuint width.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _)(queue_issue_types_in_view choices phase previous inputs states view)(id,Fuint width)Member). Qed.
Lemma issue_reference {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) sink source width :
 List.In(@Sfcnct VarOrder.T sink (@Eref VarOrder.T source))issue_connections -> List.In(sink,Fuint width)queue_issue_type_frontier ->
 Store.acc sink(L.lane_store view)=C.fit(Fuint width)(Store.acc source(L.lane_store view)).
Proof.
 move=> Member Typed. apply(L.lane_reference_connection view sink source width);[exact(issue_connection_pending _ _ Member)|exact(issue_wire_type view _ _ Typed)].
Qed.
Ltac issue_ref := apply issue_reference;[cbn[issue_connections List.In];tauto|cbn[queue_issue_type_frontier List.In];tauto].
'''
for name,target,w,num,path,source in paths:
 s+=f'''Lemma isu_{name}_from_queue {{choices phase previous inputs states}}(view:V.edge_view choices phase previous inputs states) :
 Store.acc ({source}%num)(L.lane_store view)=from_nat {w} {num} -> Store.acc ({target}%num)(L.lane_store view)=from_nat {w} {num}.
Proof.
 move=> Source.
'''
 for k,(p,i,j)in enumerate(path):s+=f' have Edge{k} : Store.acc ({i}%num)(L.lane_store view)=C.fit(Fuint {w})(Store.acc ({j}%num)(L.lane_store view)) by issue_ref.\n'
 s+=' by rewrite '+' '.join('Edge'+str(k)for k in reversed(range(len(path))))+' Source.\nQed.\nPrint Assumptions isu_'+name+'_from_queue.\n'
s+='End QueueIssueWire.\n';(v/'proof/DUTQueueIssueWire.v').write_text(s)
print([(n,i,len(path),source)for n,i,w,num,path,source in paths])
