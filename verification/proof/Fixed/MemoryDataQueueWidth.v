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
 MemoryDataWidthRoute MemoryDataHistory MemoryDataCapture MemoryDataSizes MemoryDataBypass.
From NutFixed Require Import MemoryDataWidth MemoryDataQueueMemory MemoryDataQueueHistory.
Module QueueWidth.
Import ActualFlatEdgeView ActualRegisterLane MemoryDataBypass.MemoryDataBypass
 MemoryDataQueueMemory.MemoryDataQueueMemory.
Module Q := MemoryDataQueueHistory.MemoryDataQueueHistory.
Module H := WidthHistory.
Module D := MemoryDataSizes.MemoryDataSizes.
Definition channel (read:bool) := if read then LoadWidth else StoreWidth.
Definition destination (read:bool) a b s :=
 D.selected (if read then D.ld else D.st) s = Some (D.tag a b).
Definition supported read choices inputs :=
 exists a b, Q.trace (channel read) choices inputs (H.source read a b) (destination read a b).
Lemma emit read a b
 {choices phase prev input states} (v:edge_view choices phase prev input states) :
 H.recorded a b (lane_store v) -> Q.response (channel read) (lane_store v) ->
 Store.acc (report (link (channel read))) (lane_store v) = D.encoded a b.
Proof.
 move=> Saved [Fire Kind]. unfold H.recorded in Saved.
 have [Load Store] := MemoryDataWidthRoute.MemoryDataWidthRoute.active_report_widths v Fire.
 destruct read.
 - change (Store.acc 9050%num (lane_store v) = D.encoded a b). rewrite (Load Kind) Saved. exact (H.fit a b).
 - change (Store.acc 9042%num (lane_store v) = D.encoded a b). have [Nr Wr] := Kind. rewrite (Store Nr Wr) Saved. exact (H.fit a b).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem verified read choices inputs result :
 generated_lo_run choices inputs = Some result -> supported read choices inputs ->
 CheckerRows.CheckerRows.property (target (path (link (channel read)))) choices
  (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run [a [b History]].
 apply (Q.checked (channel read) choices (H.source read a b) (destination read a b)
   (H.recorded a b) (D.encoded a b)
   (fun _ _ _ _ v => H.save v read a b)
   (fun _ _ _ _ v => H.keep v a b)
   (fun _ _ _ _ v => H.carry v a b)
   (fun _ _ _ _ v => emit read a b v) inputs result Run History).
 move=> state te Snap Decode Active. destruct read.
 - exact (D.load Snap a b Decode Active).
 - exact (D.store Snap a b Decode Active).
Qed.
End QueueWidth.

Definition store_width_buffered := QueueWidth.supported false.
Theorem store_width_from_queue choices inputs result :
 generated_lo_run choices inputs = Some result -> store_width_buffered choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_5_82 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof. exact (QueueWidth.verified false choices inputs result). Qed.
Print Assumptions store_width_from_queue.

Definition load_width_buffered := QueueWidth.supported true.
Theorem load_width_from_queue choices inputs result :
 generated_lo_run choices inputs = Some result -> load_width_buffered choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_2_85 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof. exact (QueueWidth.verified true choices inputs result). Qed.
Print Assumptions load_width_from_queue.
(* Either the observed report passes through immediately or a previous
   response was actually written to the sole entry before dequeue. *)
Definition store_width_scope choices inputs :=
 store_width_bypass choices inputs \/ store_width_buffered choices inputs.
Theorem store_width_either_path choices inputs result :
 generated_lo_run choices inputs = Some result -> store_width_scope choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_5_82 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run [Flow|Stored].
 - exact (store_width_at_observation choices inputs result Run Flow).
 - exact (store_width_from_queue choices inputs result Run Stored).
Qed.
Print Assumptions store_width_either_path.
Definition load_width_scope choices inputs :=
 load_width_bypass choices inputs \/ load_width_buffered choices inputs.
Theorem load_width_either_path choices inputs result :
 generated_lo_run choices inputs = Some result -> load_width_scope choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_2_85 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run [Flow|Stored].
 - exact (load_width_at_observation choices inputs result Run Flow).
 - exact (load_width_from_queue choices inputs result Run Stored).
Qed.
Print Assumptions load_width_either_path.
