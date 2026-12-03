From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTQueueOperandPop DUTQueueOperandSlot0Flow DUTQueueOperandIssueWire DUTOperandSelectors ActualFlatEdgeView.
Module QS := ActualFlatEdgeView.ActualFlatEdgeView.
Module QW := DUTQueueOperandIssueWire.QueueOperandIssueWire.
Theorem queue_operand_selector_values choices phase previous inputs states
 (view:QS.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 Store.acc (312%num) (QS.C.current_values (QS.view_state view)) = [::false;false] ->
 Store.acc (857%num) (QS.C.current_values (QS.view_state view)) = from_nat 1 0 ->
 Store.acc (854%num) (QS.C.current_values (QS.view_state view)) = from_nat 1 0 ->
 Store.acc (845%num) (QS.C.current_values (QS.view_state view)) = from_nat 5 2 ->
 Store.acc (842%num) (QS.C.current_values (QS.view_state view)) = from_nat 5 3 ->
 Store.acc (46007%num) (QS.C.current_values (QS.view_state view)) = [::ex1] ->
 Store.acc (46181%num) (QS.C.current_values (QS.view_state view)) = [::wb1] ->
 Store.acc (46006%num) (QS.C.current_values (QS.view_state view)) = [::ex2] ->
 Store.acc (46130%num) (QS.C.current_values (QS.view_state view)) = [::wb2] ->
 forall identifier typ word, List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (QS.C.current_values (QS.view_state view)) = word.
Proof.
 move=> Tail Src1 Src2 Rs1 Rs2 Ex1 Wb1 Ex2 Wb2.
 have Pop := queue_operand_slot0_pop_in_view choices phase previous inputs states view Tail Src1 Src2 Rs1 Rs2.
 have P1 := proj2 (Pop (1215%num) (Fuint 1) (from_nat 1 0) (ltac:(cbn[queue_operand_slot0_pop_targets List.In];tauto))).
 have P2 := proj2 (Pop (1213%num) (Fuint 1) (from_nat 1 0) (ltac:(cbn[queue_operand_slot0_pop_targets List.In];tauto))).
 have R1 := proj2 (Pop (1207%num) (Fuint 5) (from_nat 5 2) (ltac:(cbn[queue_operand_slot0_pop_targets List.In];tauto))).
 have R2 := proj2 (Pop (1205%num) (Fuint 5) (from_nat 5 3) (ltac:(cbn[queue_operand_slot0_pop_targets List.In];tauto))).
 have S1 := QW.isu_operand_8103_from_queue view P1.
 have S2 := QW.isu_operand_8102_from_queue view P2.
 have I1 := QW.isu_operand_8099_from_queue view R1.
 have I2 := QW.isu_operand_8098_from_queue view R2.
 move=> identifier typ word Member.
 cbn[dut_operand_selector_frontier List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; inversion Equal; subst; assumption.
Qed.
Print Assumptions queue_operand_selector_values.
