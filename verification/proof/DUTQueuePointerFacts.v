From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueueHeadIndex DUTQueuePacketIndex DUTQueueHeadInitial DUTQueuePacketInitial.
Module DUTQueuePointerFacts.
Record pointer_facts (store:Store.t) : Prop := {
 head_bound : to_nat (Store.acc (314%num) store) < 4;
 head_encoding : Store.acc (314%num) store=from_nat 2 (to_nat (Store.acc (314%num) store));
 tail_bound : to_nat (Store.acc (312%num) store) < 4;
 tail_encoding : Store.acc (312%num) store=from_nat 2 (to_nat (Store.acc (312%num) store))
}.
Lemma head_index store (facts:pointer_facts store) :
 to_nat (Store.acc (314%num) store) < 4 /\ Store.acc (314%num) store=from_nat 2 (to_nat (Store.acc (314%num) store)).
Proof. exact (conj (head_bound store facts) (head_encoding store facts)). Qed.
Lemma tail_index store (facts:pointer_facts store) :
 to_nat (Store.acc (312%num) store) < 4 /\ Store.acc (312%num) store=from_nat 2 (to_nat (Store.acc (312%num) store)).
Proof. exact (conj (tail_bound store facts) (tail_encoding store facts)). Qed.
Theorem adjacent choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 pointer_facts (ActualRegisterLane.ActualRegisterLane.lane_store after).
Proof.
 have [H HE]:=DUTQueueHeadIndex.DUTQueueHeadIndex.actual_head_index _ _ _ _ _ _ _ _ before after.
 have [T TE]:=DUTQueuePacketIndex.DUTQueuePacketIndex.actual_tail_index _ _ _ _ _ _ _ _ before after.
 constructor; assumption.
Qed.
Theorem first choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]
 (0%num) [::] [::] initial_inputs true=Some initial ->
 pointer_facts (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Initialize.
 have H:=DUTQueueHeadInitial.DUTQueueHeadInitial.first_head_zero _ _ _ _ _ _ view Initialize.
 have T:=DUTQueuePacketInitial.DUTQueuePacketInitial.first_tail_zero _ _ _ _ _ _ view Initialize.
 constructor; rewrite ?H ?T; reflexivity.
Qed.
Print Assumptions adjacent.
Print Assumptions first.
End DUTQueuePointerFacts.
