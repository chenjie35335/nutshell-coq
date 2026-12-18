From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone LoInputKeys LoEvalInputs LoSettledMemorySnapshot.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot
 CheckerWiring CheckerRoutes MemoryDataBypass MemoryDataQueueMemory MemoryDataQueuePorts.
Module MemoryDataQueueEdge.
Import CheckerRows.CheckerRows MemoryDataBypass.MemoryDataBypass
 MemoryDataQueueMemory.MemoryDataQueueMemory MemoryDataQueuePorts.MemoryDataQueuePorts.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Runtime.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states)
 (Run:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous inputs false = Some states).
Local Notation s := (lane_store view).
Lemma snapshot : exists te, S.snapshot choices phase states (view_state view) te.
Proof.
 have [state [te Snap]] := S.evaluated _ _ _ _ _ _ Run.
 have Root:= S.root Snap. rewrite (view_root view) in Root.
 have Eq:=Some_inj Root. subst state. by exists te.
Qed.
(* Projection of the physical writer, including its enable and mask.
   A disabled validif is never evaluated as a payload. *)
Lemma update f bit : Store.acc (fire f) s = [::bit] ->
 cell f (C.next_memories (view_state view)) =
 if bit then C.fit (Fuint (size_of (link f))) (Store.acc (report (link f)) s)
 else cell f (previous_ram previous).
Proof.
 move=> Gate. have [te Snap] := snapshot.
 have [state [Root Writes]] := successful_queue_memory_write f _ _ _ _ _ Run.
 rewrite (view_root view) in Root. have Eq:=Some_inj Root. subst state.
 have Contents := actual_writer_contents f s _ _ Writes [::false].
 have [Enable Active] := MemoryDataQueuePorts.MemoryDataQueuePorts.writer Snap f bit Gate.
 destruct bit.
 - have [Mask [Address Data]] := Active Logic.eq_refl.
   rewrite Enable Mask Address Data dtype fitted_twice in Contents. exact Contents.
 - rewrite Enable in Contents. exact Contents.
Qed.
(* Read latency zero selects the prior memory even if another write
   occurs at this edge. *)
Lemma old_value f : Store.acc (ram (link f)) s = cell f (previous_ram previous).
Proof.
 have [te Snap] := snapshot. have [Addr En] := MemoryDataQueuePorts.MemoryDataQueuePorts.reader Snap f.
 have Valid : C.valid_sample lo_module_0_ports inputs = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _ nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have [executed History] := N.successful_settle_history _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (view_settle view).
 have Latency : read_latency (memory f) = 0 by destruct f.
 have Read := LoSettledMemorySnapshot.LoSettledMemorySnapshot.history_async_single_reader
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History nut_pending_targets_nodup Disjoint
    (memory_pending f) (single_reader f) Latency En.
 rewrite (output f) Addr in Read. exact Read.
Qed.
Lemma from_ram f : is_zero (Store.acc (empty_flag (link f)) s) = true ->
 Store.acc (left_source (path (link f))) s =
 C.fit (Fuint (size_of (link f))) (cell f (previous_ram previous)).
Proof.
 move=> Full. have [te Snap] := snapshot.
 have /andP [_ /andP [In Out]] := N.all_list_member _ _ _ _ MemoryDataBypass.MemoryDataBypass.validated (linked f).
 have [_ A] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes Snap _ _ (MemoryDataBypass.MemoryDataBypass.present _ (linked f))) Logic.eq_refl.
 unfold MemoryDataBypass.MemoryDataBypass.body in A.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
    !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in A.
 cbn [L.type_of_fexpr] in A. unfold lane_store in Full.
 rewrite (wire Snap _ _ In) (wire Snap _ _ Out) Full in A.
 rewrite ?Nat.max_id ?maxnn ?subnn ?zext0 in A.
 rewrite -(old_value f). exact A.
Qed.
End Runtime.
End MemoryDataQueueEdge.
