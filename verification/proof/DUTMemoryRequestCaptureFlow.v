From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ValueFlowCertificates ValueFlowTypedTargets DUTMemoryReportRequestBindings.
Module DUTMemoryRequestCaptureFlow.
Definition command(write:bool):=[::write;false;false;false].
Definition capture_frontier write := [::(105%num,(Fuint 1,[::true]));(99%num,(Fuint 4,command write))].
Definition capture_nodes := DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.statements.
Lemma read_certificate write : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 1835%num(Fuint 1)[:: ~~write](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(capture_frontier write)capture_nodes)=true.
Proof. destruct write;vm_compute;reflexivity. Qed.
Lemma write_certificate write : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 1852%num(Fuint 1)[::write](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(capture_frontier write)capture_nodes)=true.
Proof. destruct write;vm_compute;reflexivity. Qed.
Theorem capture_values choices phase path te store write :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store(capture_frontier write) ->
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store)capture_nodes ->
 Store.acc 1835%num store=[:: ~~write] /\ Store.acc 1852%num store=[::write].
Proof.
 move=>Frontiers Equations. split.
 - exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations(read_certificate write))).
 - exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations(write_certificate write))).
Qed.
Print Assumptions capture_values.
End DUTMemoryRequestCaptureFlow.
