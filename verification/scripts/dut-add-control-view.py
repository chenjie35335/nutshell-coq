#!/usr/bin/env python3
from pathlib import Path
import json
v=Path(__file__).resolve().parents[1]
r=json.loads((v/'reports/dut-add-decoder1-dependencies.json').read_text());w=json.loads((v/'reports/dut-add-exu-wen-dependencies.json').read_text())
head='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView DUTAddControlTypes DUTAddDecoderFlow DUTAddWenFlow.
Module DCV := ActualFlatEdgeView.ActualFlatEdgeView.
'''
s=head
for label,data,const in [('decoder',r,'dut_add_decoder_nodes'),('wen',w,'dut_add_wen_nodes')]:
 positions=[p for _,p in data['nodes']]
 s+=f'Definition dut_{label}_positions : seq(nat*nat) := [::'+ ';'.join(f'({p//128},{p%128})'for p in positions)+'].\n'
 s+=f'''Lemma dut_{label}_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2) dut_{label}_positions = {const}.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_{label}_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) dut_{label}_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_{label}_node_member statement : List.In statement {const} -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- dut_{label}_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst statement.
 have Valid := TFN.all_list_member _ _ _ position dut_{label}_position_valid Position.
 move/andP: Valid => [Bound Has]. rewrite <- segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma dut_{label}_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end) {const}=true.
Proof. reflexivity. Qed.
Lemma dut_{label}_nodes_in_view choices phase previous inputs states (view:DCV.edge_view choices phase previous inputs states) :
 List.Forall (DVF.actual_node_equation choices phase [::] (DCV.view_types view) (DCV.C.current_values(DCV.view_state view))) {const}.
Proof.
 apply List.Forall_forall. move=> statement Member.
 have Flag:=TFN.all_list_member _ _ _ statement dut_{label}_nodes_tag Member.
 destruct statement;try discriminate.
 apply(DCV.view_nodes view). apply type_source_snode_pending. exact(dut_{label}_node_member _ Member).
Qed.
'''
s+='''Lemma dut_control_view_type choices phase previous inputs states (view:DCV.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) dut_add_control_type_frontier -> TE.vtyp identifier (DCV.view_types view)=typ.
Proof.
 move=> Member. exact(proj1(List.Forall_forall _ _) (dut_add_control_types_in_view choices phase previous inputs states view) (identifier,typ) Member).
Qed.
Theorem dut_add_decoder_in_view choices phase previous inputs states (view:DCV.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In(identifier,(typ,word)) dut_add_decoder_frontier -> Store.acc identifier (DCV.C.current_values(DCV.view_state view))=word) ->
 forall identifier typ word, List.In(identifier,(typ,word)) dut_add_decoder_targets ->
 TE.vtyp identifier (DCV.view_types view)=typ /\\ Store.acc identifier (DCV.C.current_values(DCV.view_state view))=word.
Proof.
 move=> Values. apply(dut_add_decoder_from_frontiers choices phase [::] (DCV.view_types view) (DCV.C.current_values(DCV.view_state view))).
 - apply List.Forall_forall. move=> [identifier [typ word]] Member. split; last exact(Values _ _ _ Member).
   cbn [dut_add_decoder_frontier List.In] in Member.
   repeat destruct Member as [Equal|Member];try contradiction;inversion Equal;subst;
   apply(dut_control_view_type choices phase previous inputs states view); unfold dut_add_control_type_frontier;repeat(first[left;reflexivity|right]).
 - exact(dut_decoder_nodes_in_view choices phase previous inputs states view).
Qed.
Print Assumptions dut_decoder_nodes_in_view.
Print Assumptions dut_wen_nodes_in_view.
Print Assumptions dut_add_decoder_in_view.
'''
s += 'Theorem dut_add_masked_wen_in_view choices phase previous inputs states (view:DCV.edge_view choices phase previous inputs states)\n flush valid storemis loadmis csrfix pagefault :\n (forall identifier typ word, List.In(identifier,(typ,word)) (dut_add_wen_frontier flush valid storemis loadmis csrfix pagefault) -> Store.acc identifier (DCV.C.current_values(DCV.view_state view))=word) ->\n TE.vtyp (41698%num) (DCV.view_types view)=Fuint 1 /\\ Store.acc (41698%num) (DCV.C.current_values(DCV.view_state view))=[::true].\nProof.\n move=> Values. apply(dut_add_wen_from_frontiers choices phase [::] (DCV.view_types view) (DCV.C.current_values(DCV.view_state view)) flush valid storemis loadmis csrfix pagefault).\n - apply List.Forall_forall. move=> [identifier [typ word]] Member. split; last exact(Values _ _ _ Member).\n   cbn [dut_add_wen_frontier List.In] in Member.\n   repeat destruct Member as [Equal|Member];try contradiction;inversion Equal;subst;\n   apply(dut_control_view_type choices phase previous inputs states view); unfold dut_add_control_type_frontier;repeat(first[left;reflexivity|right]).\n - exact(dut_wen_nodes_in_view choices phase previous inputs states view).\nQed.\nPrint Assumptions dut_add_masked_wen_in_view.\n'
a=s.index('Theorem dut_add_decoder_in_view')
s=s[:a]+"""Lemma control_mem_list (A:eqType) (item:A) xs : item \in xs -> List.In item xs.
Proof.
 induction xs as [|head tail IH]; first discriminate.
 rewrite in_cons. move/orP=> [/eqP Equal|Tail].
 - left. symmetry. exact Equal.
 - right. exact(IH Tail).
Qed.
Lemma dut_decoder_frontier_type_coverage : all(fun field => (field.1,field.2.1) \in dut_add_control_type_frontier) dut_add_decoder_frontier = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_wen_frontier_type_coverage flush valid storemis loadmis csrfix pagefault : all(fun field => (field.1,field.2.1) \in dut_add_control_type_frontier) (dut_add_wen_frontier flush valid storemis loadmis csrfix pagefault) = true.
Proof. reflexivity. Qed.
"""+s[a:]
a=s.index('   cbn [dut_add_decoder_frontier');b=s.index('\n - exact(dut_decoder_nodes',a)
s=s[:a]+"""   apply(dut_control_view_type choices phase previous inputs states view).
   exact(control_mem_list _ _ _ (TFN.all_list_member _ _ _ _ dut_decoder_frontier_type_coverage Member))."""+s[b:]
a=s.index('   cbn [dut_add_wen_frontier');b=s.index('\n - exact(dut_wen_nodes',a)
s=s[:a]+"""   apply(dut_control_view_type choices phase previous inputs states view).
   exact(control_mem_list _ _ _ (TFN.all_list_member _ _ _ _ (dut_wen_frontier_type_coverage flush valid storemis loadmis csrfix pagefault) Member))."""+s[b:]
(v/'proof/DUTAddControlView.v').write_text(s)
