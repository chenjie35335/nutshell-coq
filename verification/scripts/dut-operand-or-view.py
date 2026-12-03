#!/usr/bin/env python3
from pathlib import Path
v=Path(__file__).resolve().parents[1]
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone OperandOrNode DUTISUOperandNodes DUTISUOperandView DUTOperandPayloadTypes ActualFlatEdgeView.
Module BV := ActualFlatEdgeView.ActualFlatEdgeView.
'''
for sink,left,right in [(46137,46139,46138),(46135,46137,46136),(46011,46135,46134),(46087,46089,46088),(46085,46087,46086),(46010,46085,46084)]:
 s+=f'''Theorem or_{sink}_in_view choices phase previous inputs states
 (view:BV.edge_view choices phase previous inputs states) :
 Store.acc ({sink}%num) (BV.C.current_values (BV.view_state view)) =
 DAC.fit (Fuint 64) (orB (Store.acc ({left}%num) (BV.C.current_values (BV.view_state view))) (Store.acc ({right}%num) (BV.C.current_values (BV.view_state view)))).
Proof.
 have E : DAN.final_node_equation choices phase [::] (BV.view_types view) (BV.C.current_values (BV.view_state view)) ({sink}%num)
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T ({left}%num)) (@Eref VarOrder.T ({right}%num))).
 {{ apply (proj1 (List.Forall_forall _ _) (dut_isu_operand_view_equations choices phase previous inputs states view) (@Snode VarOrder.T ({sink}%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T ({left}%num)) (@Eref VarOrder.T ({right}%num))))).
 cbn[dut_isu_operand_statements List.In];tauto. }}
 have LT : TE.vtyp ({left}%num) (BV.view_types view) = Fuint 64.
 {{ apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }}
 have RT : TE.vtyp ({right}%num) (BV.view_types view) = Fuint 64.
 {{ apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }}
 exact (proj2 (operand_or_node choices phase [::] _ _ ({sink}%num) ({left}%num) ({right}%num) E LT RT)).
Qed.
Print Assumptions or_{sink}_in_view.
'''
(v/'proof/DUTOperandOrView.v').write_text(s)
