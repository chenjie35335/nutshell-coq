From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView DUTLSUInputOwner DUTLSUOwnerStateEdge
 EXWBCheckerTokenStep EXValidFields EXValidBindings MemoryQueueStateCarry DUTAdd64Cone.
Module DUTLSUEmptyOwnerStep.



Theorem empty_ex_no_lsu_input choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) tokens :
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) tokens ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=None ->
 Store.acc (41573%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> [EX Other] Empty.
 have Observed : Store.acc (8009%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7680%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
 { apply EXValidFields.EXValidFields.control_reference;
   [cbn [EXValidBindings.EXValidBindings.control_equation_statements List.In]; tauto |
    cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto]. }
 have Width : size (Store.acc (8009%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = 1.
 { by rewrite Observed dut_fit_uint_low size_low. }
 have [bit Word] := MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ Width.
 rewrite Empty in EX. unfold NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in EX. rewrite Word in EX.
 destruct bit; first discriminate.
 exact (DUTLSUInputOwner.DUTLSUInputOwner.invalid_ex_disables_lsu choices phase previous inputs states view Word).
Qed.
Theorem empty_ex_preserves_idle choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) tokens :
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) tokens ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=None ->
 Store.acc (44938%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=[::false;false;false] ->
 Store.acc (44938%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::false;false;false].
Proof.
 move=> Valid Empty Idle.
 exact (DUTLSUOwnerStateEdge.DUTLSUOwnerStateEdge.idle_preserved choices p0 p1 older i0 s0 i1 s1 before after
 Idle (empty_ex_no_lsu_input choices p0 older i0 s0 before tokens Valid Empty)).
Qed.
Print Assumptions empty_ex_preserves_idle.
End DUTLSUEmptyOwnerStep.
