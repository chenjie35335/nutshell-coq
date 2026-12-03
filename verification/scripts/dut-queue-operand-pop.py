#!/usr/bin/env python3
from pathlib import Path
import json
v=Path(__file__).resolve().parents[1];r=json.loads((v/'reports/dut-queue-operand-slot0-pop.json').read_text())
args=' '.join(f'(Store.acc ({n}%num) (QV.C.current_values (QV.view_state view)))' for n in r['arbitrary_word_parameters'])
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTQueueOperandSlot0Flow DUTQueueOperandSlot0Types DUTQueueOperandValidIf DUTQueueOperandPopEquations ActualFlatEdgeView.
Module QV := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem queue_operand_slot0_pop_in_view choices phase previous inputs states
 (view:QV.edge_view choices phase previous inputs states) :
 Store.acc (312%num) (QV.C.current_values (QV.view_state view)) = [::false;false] ->
 Store.acc (857%num) (QV.C.current_values (QV.view_state view)) = from_nat 1 0 ->
 Store.acc (854%num) (QV.C.current_values (QV.view_state view)) = from_nat 1 0 ->
 Store.acc (845%num) (QV.C.current_values (QV.view_state view)) = from_nat 5 2 ->
 Store.acc (842%num) (QV.C.current_values (QV.view_state view)) = from_nat 5 3 ->
 forall identifier typ word, List.In (identifier,(typ,word)) queue_operand_slot0_pop_targets ->
 TE.vtyp identifier (QV.view_types view)=typ /\ Store.acc identifier (QV.C.current_values (QV.view_state view))=word.
Proof.
 move=> Tail Src1 Src2 Rs1 Rs2.
'''
for sink,prem in [(2173,'Src1'),(2176,'Src2'),(2185,'Rs1'),(2188,'Rs2')]:
 s+=f' have [T{sink} V{sink}] := queue_validif_{sink}_in_view choices phase previous inputs states view Tail.\n rewrite {prem} in V{sink}.\n'
s+=f''' have Frontier : QVF.frontier_facts (QV.view_types view) (QV.C.current_values (QV.view_state view)) (queue_operand_slot0_pop_frontier {args}).
 {{ unfold QVF.frontier_facts, queue_operand_slot0_pop_frontier.
'''
for n in r['frontier']:
 s+=' constructor.\n - split.\n'
 if n in [2173,2176,2185,2188]:s+=f'   + exact T{n}.\n   + exact V{n}.\n'
 else:
  s+='   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.\n'
  s+='   + '+('exact Tail.' if n==312 else 'reflexivity.')+'\n'
s+=' constructor. }\n'
s+=f''' exact (queue_operand_slot0_pop_from_frontiers choices phase [::] (QV.view_types view) (QV.C.current_values (QV.view_state view)) {args} Frontier (queue_operand_pop_equations_in_view choices phase previous inputs states view)).
Qed.
Print Assumptions queue_operand_slot0_pop_in_view.
'''
(v/'proof/DUTQueueOperandPop.v').write_text(s)
