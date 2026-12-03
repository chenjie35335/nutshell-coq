#!/usr/bin/env python3
from pathlib import Path
import json,re
v=Path(__file__).resolve().parents[1];push=json.loads((v/'reports/dut-queue-operand-slot0-push.json').read_text());pop=json.loads((v/'reports/dut-queue-slot0-pop.json').read_text());vi=[[2182,63389],[2179,63393],[2194,63373],[2191,63377],[2056,63557]]
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView DUTAddControlView DUTQueueOperandPushTypes DUTQueueOperandPushFlow QueueSlot0ValidIf.
Module QSV:=ActualFlatEdgeView.ActualFlatEdgeView.
Definition queue_validif_nodes : seq LoCircuit.LoCircuit.stmt := [::'''+ ';'.join('lo_module_0_stmt_'+str(p)for _,p in vi)+'].\n'
for label,data,const in [('push',push['nodes'],'queue_operand_slot0_push_nodes')]:
 s+=f'Definition queue_{label}_positions : seq(nat*nat) := [::'+ ';'.join(f'({p//128},{p%128})'for _,p in data)+'].\n'
 s+=f'''Lemma queue_{label}_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) queue_{label}_positions={const}.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_{label}_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) queue_{label}_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_{label}_node_member st : List.In st {const} -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- queue_{label}_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos queue_{label}_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma queue_{label}_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end){const}=true.
Proof. reflexivity. Qed.
Lemma queue_{label}_nodes_in_view choices phase previous inputs states (view:QSV.edge_view choices phase previous inputs states) :
 List.Forall(QVF.actual_node_equation choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view))){const}.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Flag:=TFN.all_list_member _ _ _ st queue_{label}_nodes_tag Member.
 destruct st;try discriminate.
 apply(QSV.view_nodes view). apply type_source_snode_pending. exact(queue_{label}_node_member _ Member).
Qed.
'''
s+='''Lemma queue_slot0_view_type {choices phase previous inputs states}(view:QSV.edge_view choices phase previous inputs states) identifier typ :
 List.In(identifier,typ) queue_operand_push_type_frontier -> TE.vtyp identifier(QSV.view_types view)=typ.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _) (queue_operand_push_types_in_view choices phase previous inputs states view) (identifier,typ) Member). Qed.
'''
args=' '.join('w'+str(i)for i in push['arbitrary_word_parameters'])
s+=f'''Lemma queue_push_frontier_type_coverage ({args}:bits) : all(fun field=>(field.1,field.2.1) \\in queue_operand_push_type_frontier)(queue_operand_slot0_push_frontier {args})=true.
Proof. reflexivity. Qed.
Theorem queue_operand_slot0_push_in_view choices phase previous inputs states(view:QSV.edge_view choices phase previous inputs states) ({args}:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_operand_slot0_push_frontier {args}) -> Store.acc identifier(QSV.C.current_values(QSV.view_state view))=word) ->
 forall identifier typ word,List.In(identifier,(typ,word))queue_operand_slot0_push_targets ->
 TE.vtyp identifier(QSV.view_types view)=typ /\\ Store.acc identifier(QSV.C.current_values(QSV.view_state view))=word.
Proof.
 move=> Values. apply(queue_operand_slot0_push_from_frontiers choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view)) {args}).
 - apply List.Forall_forall. move=> [identifier [typ word]] Member. split;last exact(Values _ _ _ Member).
   apply(queue_slot0_view_type view). exact(control_mem_list _ _ _ (TFN.all_list_member _ _ _ _ (queue_push_frontier_type_coverage {args}) Member)).
 - exact(queue_push_nodes_in_view choices phase previous inputs states view).
Qed.
'''
s+='Print Assumptions queue_operand_slot0_push_in_view.\n'
(v/'proof/DUTQueueOperandPushView.v').write_text(s)
