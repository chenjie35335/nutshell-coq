#!/usr/bin/env python3
from pathlib import Path
import json
v=Path(__file__).resolve().parents[1];push=json.loads((v/'reports/dut-queue-slot0-push.json').read_text());pop=json.loads((v/'reports/dut-queue-slot0-pop.json').read_text())
pa=' '.join(f'(Store.acc ({i}%num) store)'for i in push['arbitrary_word_parameters']);oa=' '.join(f'(Store.acc ({i}%num) store)'for i in pop['arbitrary_word_parameters'])
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ActualFlatEdgeView DUTAddControlView DUTQueueSlot0Flow DUTQueueSlot0Push DUTQueueSlot0Carry DUTQueueSlot0Pop DUTQueueIssueWire DUTQueueSlot0PayloadFacts.
Module QueueSlot0Branch.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module P:=DUTQueueSlot0Push.QueueSlot0Push.
Module K:=DUTQueueSlot0Carry.QueueSlot0Carry.
Module O:=DUTQueueSlot0Pop.QueueSlot0Pop.
Module I:=DUTQueueIssueWire.QueueIssueWire.
Definition port0_add_values := [::'''+ ';'.join(f'({int(i)}%num,(Fuint '+str({314:2,1332:1,1330:1,2221:1,2223:1,3342:5,3343:1,3346:7,3347:3,3388:64}[int(i)])+',from_nat '+str({314:2,1332:1,1330:1,2221:1,2223:1,3342:5,3343:1,3346:7,3347:3,3388:64}[int(i)])+f' {num}))'for i,num in push['fixed_values'].items())+'''].
Definition port0_add_event store := forall identifier typ word,List.In(identifier,(typ,word))port0_add_values -> Store.acc identifier store=word.
Definition actual_push_frontier store := queue_slot0_push_frontier '''+pa+'''.
Definition actual_pop_frontier store := queue_slot0_pop_frontier '''+oa+'''.
Lemma actual_push_coverage store : all(fun field=>(field \\in port0_add_values) || (Store.acc field.1 store==field.2.2))(actual_push_frontier store)=true.
Proof. cbn[actual_push_frontier queue_slot0_push_frontier port0_add_values all]. rewrite !eqxx. reflexivity. Qed.
Lemma actual_push_values store : port0_add_event store -> forall identifier typ word,List.In(identifier,(typ,word))(actual_push_frontier store)->Store.acc identifier store=word.
Proof.
 move=> Event identifier typ word Member.
 have Covered:=TFN.all_list_member _ _ _ _ (actual_push_coverage store) Member.
 move/orP:Covered=>[Chosen|/eqP Equal].
 - exact(Event _ _ _ (control_mem_list _ _ _ Chosen)).
 - exact Equal.
Qed.
Lemma actual_pop_other_values store : Store.acc (312%num)store=[::false;false] ->
 forall identifier typ word,List.In(identifier,(typ,word))(actual_pop_frontier store)->identifier \\notin O.validif_ids -> Store.acc identifier store=word.
Proof.
 move=> Tail.
 have Check:all(fun field=>if field.1 \\in O.validif_ids then true else Store.acc field.1 store==field.2.2)(actual_pop_frontier store)=true.
 {cbn[actual_pop_frontier queue_slot0_pop_frontier O.validif_ids all]. rewrite Tail !eqxx. reflexivity. }
 move=> identifier typ word Member Outside.
 have Covered:=TFN.all_list_member _ _ _ _ Check Member.
 cbn[fst snd] in Covered. have Absent: (identifier \\in O.validif_ids)=false by exact(negbTE Outside).
 rewrite Absent in Covered. exact(eqP Covered).
Qed.
'''
s+='''Lemma payload_values_from_fields store :
 Store.acc (848%num)store=from_nat 7 64 -> Store.acc (851%num)store=from_nat 3 0 ->
 Store.acc (836%num)store=from_nat 5 1 -> Store.acc (839%num)store=from_nat 1 1 ->
 Store.acc (974%num)store=from_nat 64 3211443 ->
 forall identifier typ word,List.In(identifier,(typ,word))O.slot0_payload_fields -> Store.acc identifier store=word.
Proof.
 exact (queue_slot0_payload_values store).
Qed.
'''
beforeargs=' '.join(f'(Store.acc ({i}%num)(C.current_values(V.view_state before)))'for i in push['arbitrary_word_parameters']);afterargs=' '.join(f'(Store.acc ({i}%num)(C.current_values(V.view_state after)))'for i in pop['arbitrary_word_parameters'])
s+='''Theorem port0_push_then_isu_view choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 port0_add_event(C.current_values(V.view_state before)) ->
 Store.acc (2%num)(C.current_values(V.view_state before))=[::false] ->
 Store.acc (312%num)(C.current_values(V.view_state after))=[::false;false] ->
 Store.acc (8336%num)(C.current_values(V.view_state after))=from_nat 7 64 /\\
 Store.acc (8337%num)(C.current_values(V.view_state after))=from_nat 3 0 /\\
 Store.acc (8332%num)(C.current_values(V.view_state after))=from_nat 5 1 /\\
 Store.acc (8333%num)(C.current_values(V.view_state after))=from_nat 1 1 /\\
 Store.acc (8378%num)(C.current_values(V.view_state after))=from_nat 64 3211443.
Proof.
 move=> Event Reset Tail.
 have Values:=actual_push_values _ Event.
'''
for n,i,w,num in [('func',848,7,64),('fu',851,3,0),('dest',836,5,1),('wen',839,1,1),('instr',974,64,3211443)]:
 s+=f''' have Next_{n}:=P.next_{n} choices first_phase older first_inputs middle before {beforeargs} Values Reset.
 have Carry_{n}:=K.current_{n} choices first_phase phase older first_inputs middle inputs states before after.
 have Current_{n}:Store.acc ({i}%num)(C.current_values(V.view_state after))=from_nat {w} {num} by rewrite Carry_{n} Next_{n}.
'''
s+=''' have Slots:=payload_values_from_fields _ Current_func Current_fu Current_dest Current_wen Current_instr.
 have Special:=O.validif_values_in_view choices phase middle inputs states after Tail Slots.
'''
s+=f''' have Pop:=O.queue_slot0_pop_in_view choices phase middle inputs states after {afterargs} Special (actual_pop_other_values _ Tail).
'''
for n,i,w,num in [('func',1209,7,64),('fu',1211,3,0),('dest',1201,5,1),('wen',1203,1,1),('instr',1293,64,3211443)]:
 s+=f''' have Member_{n}:List.In(({i}%num),(Fuint {w},from_nat {w} {num}))queue_slot0_pop_targets.
 {{cbn[queue_slot0_pop_targets List.In];tauto. }}
 have Selected_{n}:=proj2(Pop ({i}%num)(Fuint {w})(from_nat {w} {num}) Member_{n}).
'''
s+=' repeat split.\n'
for n in ['func','fu','dest','wen','instr']:s+=f'- exact(I.isu_{n}_from_queue after Selected_{n}).\n'
s+='Qed.\nPrint Assumptions port0_push_then_isu_view.\nEnd QueueSlot0Branch.\n';(v/'proof/DUTQueueSlot0Branch.v').write_text(s)
