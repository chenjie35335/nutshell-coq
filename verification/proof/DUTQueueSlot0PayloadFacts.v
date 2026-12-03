From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTQueueSlot0Pop FieldValueFacts.
Module O:=DUTQueueSlot0Pop.QueueSlot0Pop.
Theorem queue_slot0_payload_values store :
 Store.acc (848%num) store=from_nat 7 64 ->
 Store.acc (851%num) store=from_nat 3 0 ->
 Store.acc (836%num) store=from_nat 5 1 ->
 Store.acc (839%num) store=from_nat 1 1 ->
 Store.acc (974%num) store=from_nat 64 3211443 ->
 forall identifier typ word, List.In (identifier,(typ,word)) O.slot0_payload_fields ->
 Store.acc identifier store=word.
Proof.
 move=> Op Fu Dest Wen Inst.
 have Fields:List.Forall (field_value (fun id=>Store.acc id store)) O.slot0_payload_fields.
 { unfold O.slot0_payload_fields.
   apply field_values_cons; [exact Op|].
   apply field_values_cons; [exact Fu|].
   apply field_values_cons; [exact Dest|].
   apply field_values_cons; [exact Wen|].
   apply field_values_cons; [exact Inst|].
   constructor. }
 move=> identifier typ word Member.
 exact (field_values_lookup _ _ _ _ _ Fields Member).
Qed.
Print Assumptions queue_slot0_payload_values.
