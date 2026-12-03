#!/usr/bin/env python3
from pathlib import Path
import re
root=Path(__file__).resolve().parents[1]
model=(root/'proof/NutCoreModel.v').read_text()
expr=re.search(r'^Definition lo_module_0_stmts : .*? := (.*?)\.$',model,re.M)[1]
tokens=re.findall(r'lo_module_0_stmts_chunk_\d+|\+\+|[()]',expr);at=0
def parse():
 global at
 token=tokens[at];at+=1
 if token!='(':return int(token.rsplit('_',1)[1])
 left=parse();assert tokens[at]=='++';at+=1;right=parse();assert tokens[at]==')';at+=1
 return left,right
tree=parse();count=len(re.findall(r'^Definition lo_module_0_stmts_chunk_',model,re.M))
def text(t):return f'lo_module_0_stmts_chunk_{t}' if isinstance(t,int) else f'({text(t[0])} ++ {text(t[1])})'
def proof(t):
 if isinstance(t,int):return f'reference_frontier_chunk_{t}'
 return f'(reference_frontier_safe_join {text(t[0])} {text(t[1])} {proof(t[0])} {proof(t[1])})'
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel FastLoEvaluation FastLoSegments NutCoreSegmentCertificates
 TypeFlowCertificates ReferenceAddPathTypes ActualFlatEdgeView X0ConnectionEquations.
Module RFC := LoCircuit.LoCircuit.
Module RFR := LoFormalCircuit.LoFormalCircuit.
Module RFX := X0ConnectionEquations.X0ConnectionEquations.
Module RFV := ActualFlatEdgeView.ActualFlatEdgeView.
Definition type_frontier_statement_safe fields (statement:fstmt VarOrder.T) := match statement with
 | Snode sink _ => all (fun field:VarOrder.T*fgtyp => field.1 != sink) fields | _ => true end.
Lemma type_frontier_safe_outside fields statements identifier typ :
 List.In (identifier,typ) fields -> all (type_frontier_statement_safe fields) statements = true ->
 all (RFX.type_node_outside identifier) statements = true.
Proof.
 move=> Member. induction statements as [|head tail IH]; first reflexivity.
 move/andP => [Head Tail]. apply/andP. split; [|exact (IH Tail)].
 destruct head; try reflexivity.
 exact (TFN.all_list_member _ _ _ (identifier,typ) Head Member).
Qed.
Lemma type_frontier_all_filter {A} (p q:A->bool) statements :
 all p statements = true -> all p (filter q statements) = true.
Proof.
 induction statements as [|head tail IH]; first reflexivity.
 move/andP => [Head Tail]. cbn [filter]. case: (q head); [cbn[all];rewrite Head (IH Tail)|exact(IH Tail)]. reflexivity.
Qed.
Lemma type_frontier_safe_pending fields statements :
 all (type_frontier_statement_safe fields) statements = true ->
 all (type_frontier_statement_safe fields) (RFC.pending statements) = true.
Proof. unfold RFC.pending. apply type_frontier_all_filter. Qed.
Lemma type_frontier_find_frame identifier first second :
 TE.find identifier first = TE.find identifier second -> TE.vtyp identifier first = TE.vtyp identifier second.
Proof. unfold TE.vtyp. move=> Found. rewrite Found. reflexivity. Qed.
Lemma type_frontier_facts_from_bool table fields :
 all (fun field:VarOrder.T*fgtyp => TE.vtyp field.1 table == field.2) fields = true ->
 frontier_type_facts table fields.
Proof.
 move=> Check. apply List.Forall_forall. move=> [identifier typ] Member.
 exact (eqP (TFN.all_list_member _ _ _ (identifier,typ) Check Member)).
Qed.
Theorem type_frontier_settle_preserves choices phase path modules memories reads child fuel
 statements known initial_store initial_types children final_store final_types final_known final_children fields :
 all (type_frontier_statement_safe fields) statements = true ->
 frontier_type_facts initial_types fields ->
 RFR.settle choices phase path modules memories reads child fuel statements known initial_store initial_types children =
 Some(final_store,final_types,final_known,final_children) -> frontier_type_facts final_types fields.
Proof.
 move=> Safe Initial Run. apply List.Forall_forall. move=> [identifier typ] Member.
 have Outside := type_frontier_safe_outside _ _ _ _ Member Safe.
 have Frame : TE.find identifier final_types = TE.find identifier initial_types.
 { eapply RFX.x0_settle_type_frame; eassumption. }
 rewrite (type_frontier_find_frame _ _ _ Frame).
 exact (proj1 (List.Forall_forall _ _) Initial (identifier,typ) Member).
Qed.
Lemma reference_frontier_initial_certificate :
 all (fun field:VarOrder.T*fgtyp => TE.vtyp field.1 (RFC.type_env lo_module_0_ports nut_segment_declarations) == field.2)
 reference_add_type_frontier = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_frontier_initial_facts :
 frontier_type_facts (RFC.type_env lo_module_0_ports lo_module_0_stmts) reference_add_type_frontier.
Proof.
 rewrite type_env_filter nut_segment_declarations_correct.
 exact (type_frontier_facts_from_bool _ _ reference_frontier_initial_certificate).
Qed.
Lemma reference_frontier_safe_join (left right:seq RFC.stmt) :
 all (type_frontier_statement_safe reference_add_type_frontier) left = true ->
 all (type_frontier_statement_safe reference_add_type_frontier) right = true ->
 all (type_frontier_statement_safe reference_add_type_frontier) (left ++ right) = true.
Proof. move=> Left Right. rewrite all_cat Left Right. reflexivity. Qed.
'''
for n in range(count):
 s+=f'''Lemma reference_frontier_chunk_{n} :
 all (type_frontier_statement_safe reference_add_type_frontier) lo_module_0_stmts_chunk_{n} = true.
Proof. vm_compute. reflexivity. Qed.
'''
s+='Local Opaque '+' '.join(f'lo_module_0_stmts_chunk_{n}' for n in range(count))+'.\n'
s+='Lemma reference_frontier_statements_safe : all (type_frontier_statement_safe reference_add_type_frontier) lo_module_0_stmts = true.\nProof. exact '+proof(tree)+'. Qed.\n'
s+='''Local Opaque lo_module_0_stmts RFC.pending RFC.type_env.
Theorem reference_add_frontier_types_in_view choices phase previous inputs states
 (view:RFV.edge_view choices phase previous inputs states) :
 frontier_type_facts (RFV.view_types view) reference_add_type_frontier.
Proof.
 eapply type_frontier_settle_preserves.
 - apply type_frontier_safe_pending. exact reference_frontier_statements_safe.
 - exact reference_frontier_initial_facts.
 - exact (RFV.view_settle view).
Qed.
Print Assumptions reference_frontier_initial_facts.
Print Assumptions reference_frontier_statements_safe.
Print Assumptions reference_add_frontier_types_in_view.
'''
(root/'proof/ReferenceAddPathFrontier.v').write_text(s)
