From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoInputKeys LoEvalInputs LoSettledMemorySnapshot.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerSnapshot
 CheckerWiring TLBAddressQueueMemory TLBAddressQueuePorts TLBAddressReport.
Module TLBAddressQueueEdge.
Import CheckerRows.CheckerRows TLBAddressQueueMemory.TLBAddressQueueMemory TLBAddressQueuePorts.TLBAddressQueuePorts.
Import ActualFlatEdgeView ActualRegisterLane.
Definition bounded word := size word = 64 /\ high 32 word = zeros 32.
Definition all_bounded l memories := forall address,
 bounded (C.get_memory (mid (memory l)) memories address).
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
Lemma update f bit : is_zero (Store.acc (fire f) s) = ~~bit ->
 cell f (C.next_memories (view_state view)) =
 if bit then C.fit (Fuint (64)) (Store.acc (4278%num) s)
 else cell f (previous_ram previous).
Proof.
 move=> Gate. have [te Snap] := snapshot.
 have [state [Root Writes]] := successful_queue_memory_write f _ _ _ _ _ Run.
 rewrite (view_root view) in Root. have Eq:=Some_inj Root. subst state.
 have Contents := actual_writer_contents f s _ _ Writes [::false].
 have [Enable Active] := TLBAddressQueuePorts.TLBAddressQueuePorts.writer Snap f bit Gate.
 destruct bit.
 - have [Mask [Address Data]] := Active Logic.eq_refl.
   rewrite Enable Mask Address Data dtype fitted_twice in Contents. exact Contents.
 - rewrite Enable in Contents. exact Contents.
Qed.
(* Read latency zero selects the prior memory even if another write
   occurs at this edge. *)
Lemma old_value f : Store.acc (ram f) s = cell f (previous_ram previous).
Proof.
 have [te Snap] := snapshot. have [Addr En] := TLBAddressQueuePorts.TLBAddressQueuePorts.reader Snap f.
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
Lemma update_all l : all_bounded l (previous_ram previous) ->
 all_bounded l (C.next_memories (view_state view)).
Proof.
 move=> Previous address.
 have [te Snap] := snapshot.
 have [state [Root Writes]] := successful_queue_memory_write l _ _ _ _ _ Run.
 rewrite (view_root view) in Root. have Equal := Some_inj Root. subst state.
 have Contents := actual_writer_contents l s _ _ Writes address.
 pose bit := ~~ is_zero (Store.acc (fire l) s).
 have Fire : is_zero (Store.acc (fire l) s) = ~~bit by rewrite /bit negbK.
 have [Enable Active] := TLBAddressQueuePorts.TLBAddressQueuePorts.writer Snap l bit Fire.
 destruct bit.
 - have [Mask [Address Data]] := Active Logic.eq_refl.
   rewrite Enable Mask Data dtype fitted_twice in Contents.
   rewrite Contents.
   case: (address == Store.acc (addr0 (write_port l)) s); last exact (Previous address).
   have Size := TLBAddressReport.TLBAddressReport.report_size Snap.
   have Upper := TLBAddressReport.TLBAddressReport.report_upper_zero Snap.
   rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 (Store.acc 4278%num s) Size). exact (conj Size Upper).
 - rewrite Enable in Contents. rewrite Contents. exact (Previous address).
Qed.
Lemma read_bounded l : all_bounded l (previous_ram previous) -> bounded (Store.acc (ram l) s).
Proof. move=> Previous. rewrite old_value. exact (Previous [::false]). Qed.
End Runtime.
End TLBAddressQueueEdge.
Print Assumptions TLBAddressQueueEdge.update_all.
Print Assumptions TLBAddressQueueEdge.old_value.
