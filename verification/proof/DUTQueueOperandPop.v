From Coq Require Import List ZArith.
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
 have [T2173 V2173] := queue_validif_2173_in_view choices phase previous inputs states view Tail.
 rewrite Src1 in V2173.
 have [T2176 V2176] := queue_validif_2176_in_view choices phase previous inputs states view Tail.
 rewrite Src2 in V2176.
 have [T2185 V2185] := queue_validif_2185_in_view choices phase previous inputs states view Tail.
 rewrite Rs1 in V2185.
 have [T2188 V2188] := queue_validif_2188_in_view choices phase previous inputs states view Tail.
 rewrite Rs2 in V2188.
 have Frontier : QVF.frontier_facts (QV.view_types view) (QV.C.current_values (QV.view_state view)) (queue_operand_slot0_pop_frontier (Store.acc (347%num) (QV.C.current_values (QV.view_state view))) (Store.acc (350%num) (QV.C.current_values (QV.view_state view))) (Store.acc (359%num) (QV.C.current_values (QV.view_state view))) (Store.acc (362%num) (QV.C.current_values (QV.view_state view))) (Store.acc (512%num) (QV.C.current_values (QV.view_state view))) (Store.acc (515%num) (QV.C.current_values (QV.view_state view))) (Store.acc (524%num) (QV.C.current_values (QV.view_state view))) (Store.acc (527%num) (QV.C.current_values (QV.view_state view))) (Store.acc (677%num) (QV.C.current_values (QV.view_state view))) (Store.acc (680%num) (QV.C.current_values (QV.view_state view))) (Store.acc (689%num) (QV.C.current_values (QV.view_state view))) (Store.acc (692%num) (QV.C.current_values (QV.view_state view)))).
 { unfold QVF.frontier_facts, queue_operand_slot0_pop_frontier.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + exact Tail.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + reflexivity.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + reflexivity.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + reflexivity.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + reflexivity.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + reflexivity.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + reflexivity.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + reflexivity.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + reflexivity.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + reflexivity.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + reflexivity.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + reflexivity.
 constructor.
 - split.
   + apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
   + reflexivity.
 constructor.
 - split.
   + exact T2173.
   + exact V2173.
 constructor.
 - split.
   + exact T2176.
   + exact V2176.
 constructor.
 - split.
   + exact T2185.
   + exact V2185.
 constructor.
 - split.
   + exact T2188.
   + exact V2188.
 constructor. }
 exact (queue_operand_slot0_pop_from_frontiers choices phase [::] (QV.view_types view) (QV.C.current_values (QV.view_state view)) (Store.acc (347%num) (QV.C.current_values (QV.view_state view))) (Store.acc (350%num) (QV.C.current_values (QV.view_state view))) (Store.acc (359%num) (QV.C.current_values (QV.view_state view))) (Store.acc (362%num) (QV.C.current_values (QV.view_state view))) (Store.acc (512%num) (QV.C.current_values (QV.view_state view))) (Store.acc (515%num) (QV.C.current_values (QV.view_state view))) (Store.acc (524%num) (QV.C.current_values (QV.view_state view))) (Store.acc (527%num) (QV.C.current_values (QV.view_state view))) (Store.acc (677%num) (QV.C.current_values (QV.view_state view))) (Store.acc (680%num) (QV.C.current_values (QV.view_state view))) (Store.acc (689%num) (QV.C.current_values (QV.view_state view))) (Store.acc (692%num) (QV.C.current_values (QV.view_state view))) Frontier (queue_operand_pop_equations_in_view choices phase previous inputs states view)).
Qed.
Print Assumptions queue_operand_slot0_pop_in_view.
