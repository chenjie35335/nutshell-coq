#!/usr/bin/env python3
from pathlib import Path
import json
v=Path(__file__).resolve().parents[1];r=json.loads((v/'reports/dut-queue-operand-bindings.json').read_text());flow=json.loads((v/'reports/dut-queue-operand-slot0-push.json').read_text());args=' '.join('w'+str(i)for i in flow['arbitrary_word_parameters'])
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTQueueOperandBindings DUTQueueOperandPushFlow DUTQueueOperandPushView RFWriteCone.
Module QueueOperandPush.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTQueueOperandBindings.DUTQueueOperandBindings.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Q:=RFWriteCone.RFWriteCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Ltac push_member := cbn[queue_operand_slot0_push_targets List.In];tauto.
'''
for l in r['lanes']:
 n,i,w,g,z=l['name'],l['id'],l['width'],l['node'],l['zero'];num={'src1':0,'src2':0,'rs1':2,'rs2':3}[n]
 s+=f'''Lemma next_{n} choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) ({args}:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_operand_slot0_push_frontier {args})->Store.acc identifier(L.lane_store view)=word) ->
 Store.acc (2%num)(L.lane_store view)=[::false] ->
 Store.acc ({i}%num)(C.next_registers(V.view_state view))=from_nat {w} {num}.
Proof.
 move=> Values Reset.
 have Decoded:=queue_operand_slot0_push_in_view choices phase previous inputs states view {args} Values.
 have Gen : TE.vtyp ({g}%num)(V.view_types view)=Fuint {w} /\\ Store.acc ({g}%num)(L.lane_store view)=from_nat {w} {num}.
 {{apply Decoded. push_member. }}
 have Zero : TE.vtyp ({z}%num)(V.view_types view)=Fuint {w} /\\ Store.acc ({z}%num)(L.lane_store view)=from_nat {w} 0.
 {{apply Decoded. push_member. }}
 have [word [Value Next]]:=L.lane_driver_value view ({i}%num) {w} (60%num) B.{n}_decl_prefix B.{n}_decl_suffix B.{n}_drive_prefix B.{n}_drive_suffix B.{n}_driver_body B.{n}_decl_split B.{n}_drive_split B.{n}_reg_member B.{n}_decl_before B.{n}_decl_after B.{n}_drive_after.
 rewrite(F.invalid_free_value B.{n}_driver_body choices phase [::](F.ConnectionBody ({i}%num))(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 unfold B.{n}_driver_body in Value. rewrite Q.value_mux in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (proj1 Gen)(proj1 Zero) !Q.value_ref Reset in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(Store.acc ({g}%num)(L.lane_store view))=Some word) in Value.
 have Word:=Some_inj Value. rewrite -Word (proj2 Gen) in Next. exact Next.
Qed.
'''
s+='\n'.join('Print Assumptions next_'+l['name']+'.'for l in r['lanes'])+'\nEnd QueueOperandPush.\n'
(v/'proof/DUTQueueOperandPush.v').write_text(s)
