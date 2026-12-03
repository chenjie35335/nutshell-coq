#!/usr/bin/env python3
from pathlib import Path
v=Path(__file__).resolve().parents[1]
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone OperandForwardMux OperandMaskedNode DUTISUOperandNodes DUTISUOperandView DUTISUOperandFrontier DUTOperandPayloadTypes ActualFlatEdgeView.
Module MV := ActualFlatEdgeView.ActualFlatEdgeView.
Lemma masked_equation_in_view choices phase previous inputs states
 (view:MV.edge_view choices phase previous inputs states) sink body :
 List.In (@Snode VarOrder.T sink body) dut_isu_operand_statements ->
 DAN.final_node_equation choices phase [::] (MV.view_types view) (MV.C.current_values (MV.view_state view)) sink body.
Proof.
 move=> Member. exact (proj1 (List.Forall_forall _ _) (dut_isu_operand_view_equations choices phase previous inputs states view) _ Member).
Qed.
'''
for sink,guard,src in [(46139,46144,46143),(46138,46007,8017),(46136,46142,8025),(46134,46141,46140),(46089,46093,8088),(46088,46006,8017),(46086,46092,8025),(46084,46091,46090)]:
 s+=f'''Theorem masked_{sink}_in_view choices phase previous inputs states
 (view:MV.edge_view choices phase previous inputs states) enabled :
 Store.acc ({guard}%num) (MV.C.current_values (MV.view_state view)) = [::enabled] ->
 Store.acc ({sink}%num) (MV.C.current_values (MV.view_state view)) = operand_mask64 enabled (Store.acc ({src}%num) (MV.C.current_values (MV.view_state view))).
Proof.
 move=> Guard.
 have E : DAN.final_node_equation choices phase [::] (MV.view_types view) (MV.C.current_values (MV.view_state view)) ({sink}%num)
 (@Emux VarOrder.T (@Eref VarOrder.T ({guard}%num)) (@Eref VarOrder.T ({src}%num)) (@Econst VarOrder.T (Fuint 1) [::false])).
 {{ apply masked_equation_in_view. cbn[dut_isu_operand_statements List.In];tauto. }}
 have T : TE.vtyp ({src}%num) (MV.view_types view) = Fuint 64.
 {{
'''
 if src in [8017,8025,8088]:s+=f''' exact (proj1 (List.Forall_forall _ _) (isu_operand_frontier_types_in_view choices phase previous inputs states view) ({src}%num,Fuint 64) (ltac:(cbn[isu_operand_frontier_type_frontier List.In];tauto))).
'''
 else:s+=' apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto.\n'
 s+=f'}}\n exact (proj2 (operand_masked_node choices phase [::] _ _ ({sink}%num) ({guard}%num) ({src}%num) enabled E T Guard)).\nQed.\n'+f'Print Assumptions masked_{sink}_in_view.\n'
(v/'proof/DUTOperandMaskedView.v').write_text(s)
