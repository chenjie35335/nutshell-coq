#!/usr/bin/env python3
from pathlib import Path
import json
v=Path(__file__).resolve().parents[1];r=json.loads((v/'reports/dut-queue-operand-bindings.json').read_text())
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTQueueOperandBindings.
Module QueueOperandCarry.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTQueueOperandBindings.DUTQueueOperandBindings.
Module C:=LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
'''
for l in r['lanes']:
 n,i,w=l['name'],l['id'],l['width']
 s+=f'''Lemma current_{n} choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc ({i}%num)(L.lane_store after)=Store.acc ({i}%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after ({i}%num) {w} (60%num) B.{n}_decl_prefix B.{n}_decl_suffix (V.view_state before)(V.view_root before) B.{n}_decl_split B.{n}_decl_after B.{n}_pending_frame).
Qed.
Print Assumptions current_{n}.
'''
s+='End QueueOperandCarry.\n';(v/'proof/DUTQueueOperandCarry.v').write_text(s)
