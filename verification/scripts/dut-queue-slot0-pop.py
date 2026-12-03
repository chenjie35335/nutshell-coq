#!/usr/bin/env python3
from pathlib import Path
import json
v=Path(__file__).resolve().parents[1];r=json.loads((v/'reports/dut-queue-slot0-pop.json').read_text());args=' '.join('w'+str(i)for i in r['arbitrary_word_parameters'])
records=[(2182,848,7,64),(2179,851,3,0),(2194,836,5,1),(2191,839,1,1),(2056,974,64,3211443)]
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ActualFlatEdgeView DUTAddControlView DUTQueueSlot0Types DUTQueueSlot0Flow DUTQueueSlot0View.
Module QueueSlot0Pop.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Definition validif_fields := [::'''+ ';'.join(f'({i}%num,(Fuint {w},from_nat {w} {num}))'for i,p,w,num in records)+'''].
Definition validif_ids : seq VarOrder.T := [::2182%num;2179%num;2194%num;2191%num;2056%num].
Definition slot0_payload_fields := [::'''+ ';'.join(f'({p}%num,(Fuint {w},from_nat {w} {num}))'for i,p,w,num in records)+'''].
Lemma validif_values_in_view choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) :
 Store.acc (312%num)(V.C.current_values(V.view_state view))=[::false;false] ->
 (forall identifier typ word,List.In(identifier,(typ,word))slot0_payload_fields -> Store.acc identifier(V.C.current_values(V.view_state view))=word) ->
 QVF.frontier_facts (V.view_types view)(V.C.current_values(V.view_state view))validif_fields.
Proof.
 move=> Tail Slots.
'''
for k,(i,p,w,num) in enumerate(records):
 s+=f''' constructor.
 - have Member : List.In(@Snode VarOrder.T ({i}%num)(@Evalidif VarOrder.T (QueueSlot0ValidIf.QueueSlot0ValidIf.index_zero (312%num))(@Eref VarOrder.T ({p}%num))))queue_validif_nodes.
   {{cbn[queue_validif_nodes List.In];tauto. }}
   have Typed : List.In({p}%num,Fuint {w})queue_slot0_type_frontier.
   {{cbn[queue_slot0_type_frontier List.In];tauto. }}
   have [FieldType Value]:=queue_slot0_validif_in_view view ({i}%num) ({p}%num) {w} Member Typed Tail.
   split;first exact FieldType.
   have Payload : Store.acc ({p}%num)(V.C.current_values(V.view_state view))=from_nat {w} {num}.
   {{apply(Slots ({p}%num)(Fuint {w})(from_nat {w} {num})). cbn[slot0_payload_fields List.In];tauto. }}
   rewrite Payload in Value. exact Value.
'''
s+=' constructor.\nQed.\n'
s+=f'''Lemma pop_frontier_coverage ({args}:bits) :
 all(fun field=>if field.1 \\in validif_ids then field \\in validif_fields else (field.1,field.2.1) \\in queue_slot0_type_frontier)(queue_slot0_pop_frontier {args})=true.
Proof. reflexivity. Qed.
Theorem queue_slot0_pop_in_view choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) ({args}:bits) :
 QVF.frontier_facts (V.view_types view)(V.C.current_values(V.view_state view))validif_fields ->
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_slot0_pop_frontier {args})-> identifier \\notin validif_ids -> Store.acc identifier(V.C.current_values(V.view_state view))=word) ->
 forall identifier typ word,List.In(identifier,(typ,word))queue_slot0_pop_targets ->
 TE.vtyp identifier(V.view_types view)=typ /\\ Store.acc identifier(V.C.current_values(V.view_state view))=word.
Proof.
 move=> Special Values. apply(queue_slot0_pop_from_frontiers choices phase [::](V.view_types view)(V.C.current_values(V.view_state view)) {args}).
 - apply List.Forall_forall. move=> [identifier [typ word]] Member.
   have Covered:=TFN.all_list_member _ _ _ _ (pop_frontier_coverage {args}) Member.
   cbn[fst snd] in Covered. case Flag:(identifier \\in validif_ids) in Covered.
   + exact(proj1(List.Forall_forall _ _) Special (identifier,(typ,word))(control_mem_list _ _ _ Covered)).
   + split.
     * exact(queue_slot0_view_type view _ _ (control_mem_list _ _ _ Covered)).
     * apply(Values _ _ _ Member). by rewrite Flag.
 - exact(queue_pop_nodes_in_view choices phase previous inputs states view).
Qed.
Print Assumptions validif_values_in_view.
Print Assumptions queue_slot0_pop_in_view.
End QueueSlot0Pop.
'''
# The indexed validif helper is a separate checked module, imported explicitly.
s=s.replace('DUTQueueSlot0View.','DUTQueueSlot0View QueueSlot0ValidIf.')
(v/'proof/DUTQueueSlot0Pop.v').write_text(s)
