#!/usr/bin/env python3
from pathlib import Path
v=Path(__file__).resolve().parents[1]
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone OperandForwardMux OperandFittedForwardMux DUTOperandSelectors DUTOperandSelectorContract DUTOperandMaskedView DUTOperandOrView ActualFlatEdgeView.
Module FV := ActualFlatEdgeView.ActualFlatEdgeView.
'''
for label,out,ors,masks,guards,ex,wb,rf in [('left',46011,[46011,46135,46137],[46139,46138,46136,46134],[46144,46007,46142,46141],'ex1','wb1',46140),('right',46010,[46010,46085,46087],[46089,46088,46086,46084],[46093,46006,46092,46091],'ex2','wb2',46090)]:
 s+=f'''Theorem {label}_forward_value_in_view choices phase previous inputs states
 (view:FV.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word, List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (FV.C.current_values (FV.view_state view)) = word) ->
 Store.acc ({out}%num) (FV.C.current_values (FV.view_state view)) =
 low 64 (if {ex} then Store.acc (8017%num) (FV.C.current_values (FV.view_state view))
 else if {wb} then Store.acc (8025%num) (FV.C.current_values (FV.view_state view))
 else Store.acc ({rf}%num) (FV.C.current_values (FV.view_state view))).
Proof.
 move=> Values.
 have G0 := selector_{guards[0]}_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values.
 have G1 : Store.acc ({guards[1]}%num) (FV.C.current_values (FV.view_state view)) = [::{ex}].
 {{ apply (Values ({guards[1]}%num) (Fuint 1) [::{ex}]). cbn[dut_operand_selector_frontier List.In];tauto. }}
 have G2 := selector_{guards[2]}_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values.
 have G3 := selector_{guards[3]}_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values.
'''
 for i,(m,b) in enumerate(zip(masks,['false',ex,f'({wb} && ~~{ex})',f'(~~{ex} && ~~{wb})'])):
  s+=f' have M{i} := masked_{m}_in_view choices phase previous inputs states view {b} G{i}.\n'
 for o in ors:s+=f' rewrite (or_{o}_in_view choices phase previous inputs states view).\n'
 s+=' rewrite M0 M1 M2 M3.\n'
 s+=f' exact (operand_fitted_forward_mux {ex} {wb} _ _ _).\nQed.\nPrint Assumptions {label}_forward_value_in_view.\n'
(v/'proof/DUTOperandForwardView.v').write_text(s)
