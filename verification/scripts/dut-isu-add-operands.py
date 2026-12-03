#!/usr/bin/env python3
from pathlib import Path
v=Path(__file__).resolve().parents[1]
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone DUTOperandSelectors DUTOperandForwardView DUTOperandZeroGateView DUTISUOperandOutput DUTAddRFContract ActualFlatEdgeView.
Module IA := ActualFlatEdgeView.ActualFlatEdgeView.
'''
for side,out,gate,reg,ex,wb in [('left',8326,46140,45960,'ex1','wb1'),('right',8325,46090,45957,'ex2','wb2')]:
 s+=f'''Theorem isu_add_{side}_operand choices phase previous inputs states
 (view:IA.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word, List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (IA.C.current_values (IA.view_state view)) = word) ->
 Store.acc ({out}%num) (IA.C.current_values (IA.view_state view)) =
 low 64 (if {ex} then Store.acc (8017%num) (IA.C.current_values (IA.view_state view))
 else if {wb} then Store.acc (8025%num) (IA.C.current_values (IA.view_state view))
 else Store.acc ({reg}%num) (IA.C.current_values (IA.view_state view))).
Proof.
 move=> Values.
 have LeftIndex : Store.acc (8099%num) (IA.C.current_values (IA.view_state view)) = from_nat 5 2.
 {{ apply (Values (8099%num) (Fuint 5) (from_nat 5 2)). cbn[dut_operand_selector_frontier List.In];tauto. }}
 have RightIndex : Store.acc (8098%num) (IA.C.current_values (IA.view_state view)) = from_nat 5 3.
 {{ apply (Values (8098%num) (Fuint 5) (from_nat 5 3)). cbn[dut_operand_selector_frontier List.In];tauto. }}
 have [ReadLeft ReadRight] := dut_add_rf_reads_from_indices choices phase previous inputs states view LeftIndex RightIndex.
 rewrite (isu_output_{out}_in_view choices phase previous inputs states view).
 rewrite ({side}_forward_value_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values).
 rewrite (zero_gate_{gate}_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values).
 rewrite {'ReadLeft' if side=='left' else 'ReadRight'} !dut_fit_uint_low.
 destruct {ex},{wb}; cbn; rewrite ?(@low_low _ 64 64 (leqnn 64)); reflexivity.
Qed.
Print Assumptions isu_add_{side}_operand.
'''
(v/'proof/DUTISUADDOperands.v').write_text(s)
