From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 MemoryDataAddressRoute MemoryDataHistory MemoryDataAddressCapture
 MemoryDataAddressReference MemoryDataRequest MemoryDataBypass.
From NutFixed Require Import MemoryDataAddress MemoryDataQueueMemory MemoryDataQueueHistory.
Module QueueAddress.
Import ActualFlatEdgeView ActualRegisterLane MemoryDataBypass.MemoryDataBypass
 MemoryDataQueueMemory.MemoryDataQueueMemory.
Module Q := MemoryDataQueueHistory.MemoryDataQueueHistory.
Module H := AddressHistory.
Module D := MemoryDataAddressReference.MemoryDataAddressReference.
Definition channel (read:bool) := if read then LoadAddress else StoreAddress.
Definition destination (read:bool) a b s :=
 D.selected (if read then D.ld else D.st) s a b.
Definition supported read choices inputs :=
 exists a b, MemoryCanonicalAddress39.canonical (D.effective a b) /\
 Q.trace (channel read) choices inputs (H.source read a b) (destination read a b).
Lemma emit read a b (Canon:MemoryCanonicalAddress39.canonical (D.effective a b))
 {choices phase prev input states} (v:edge_view choices phase prev input states) :
 H.recorded a b (lane_store v) -> Q.response (channel read) (lane_store v) ->
 Store.acc (report (link (channel read))) (lane_store v) = D.effective a b.
Proof.
 move=> Saved [Fire Kind]. unfold H.recorded in Saved.
 destruct read.
 - change (Store.acc 9052%num (lane_store v) = D.effective a b).
   rewrite (MemoryDataAddressRoute.MemoryDataAddressRoute.active_load_address v Fire Kind) Saved.
   exact (MemoryCanonicalAddress39.format_roundtrip _ Canon).
 - change (Store.acc 9044%num (lane_store v) = D.effective a b).
   have [Nr Wr] := Kind.
   rewrite (MemoryDataAddressRoute.MemoryDataAddressRoute.active_store_address v Fire Nr Wr) Saved.
   exact (MemoryCanonicalAddress39.format_roundtrip _ Canon).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem verified read choices inputs result :
 generated_lo_run choices inputs = Some result -> supported read choices inputs ->
 CheckerRows.CheckerRows.property (target (path (link (channel read)))) choices
  (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run [a [b [Canon History]]].
 apply (Q.checked (channel read) choices (H.source read a b) (destination read a b)
   (H.recorded a b) (D.effective a b)
   (fun _ _ _ _ v => H.save v read a b)
   (fun _ _ _ _ v => H.keep v a b)
   (fun _ _ _ _ v => H.carry v a b)
   (fun _ _ _ _ v => emit read a b Canon v) inputs result Run History).
 move=> state te Snap Decode Active. destruct read.
 - exact (D.load Snap a b Decode Active).
 - exact (D.store Snap a b Decode Active).
Qed.
End QueueAddress.

Definition store_address_buffered := QueueAddress.supported false.
Theorem store_address_from_queue choices inputs result :
 generated_lo_run choices inputs = Some result -> store_address_buffered choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_4_83 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof. exact (QueueAddress.verified false choices inputs result). Qed.
Print Assumptions store_address_from_queue.

Definition load_address_buffered := QueueAddress.supported true.
Theorem load_address_from_queue choices inputs result :
 generated_lo_run choices inputs = Some result -> load_address_buffered choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_1_86 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof. exact (QueueAddress.verified true choices inputs result). Qed.
Print Assumptions load_address_from_queue.
(* Either the observed report passes through immediately or a previous
   response was actually written to the sole entry before dequeue. *)
Definition store_address_scope choices inputs :=
 store_address_bypass choices inputs \/ store_address_buffered choices inputs.
Theorem store_address_either_path choices inputs result :
 generated_lo_run choices inputs = Some result -> store_address_scope choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_4_83 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run [Flow|Stored].
 - exact (store_address_at_observation choices inputs result Run Flow).
 - exact (store_address_from_queue choices inputs result Run Stored).
Qed.
Print Assumptions store_address_either_path.
Definition load_address_scope choices inputs :=
 load_address_bypass choices inputs \/ load_address_buffered choices inputs.
Theorem load_address_either_path choices inputs result :
 generated_lo_run choices inputs = Some result -> load_address_scope choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_1_86 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run [Flow|Stored].
 - exact (load_address_at_observation choices inputs result Run Flow).
 - exact (load_address_from_queue choices inputs result Run Stored).
Qed.
Print Assumptions load_address_either_path.
