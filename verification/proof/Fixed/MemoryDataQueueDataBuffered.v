From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.

From NutFixed Require Import UpdatedStatic TLBExecution PrefixInvariant.
From NutFixed Require Import CheckerRows CheckerSnapshot CheckerWiring CheckerRoutes MemoryDataBypass MemoryDataHistory
  MemoryDataQueueMemory MemoryDataQueuePorts MemoryDataQueueEdge MemoryDataQueueDequeue.
From NutFixed Require Import MemoryDataQueueHistory MemoryDataQueueDataRAM
 MemoryDataQueueDataCapture MemoryDataQueueDataChecker MemoryDataQueueData.
Module StoreDataBuffered.
Import ActualFlatEdgeView ActualRegisterLane MemoryDataQueueMemory.MemoryDataQueueMemory
 MemoryDataQueuePorts.MemoryDataQueuePorts MemoryDataQueueEdge.MemoryDataQueueEdge
 MemoryDataQueueDequeue.MemoryDataQueueDequeue.
Module Q := MemoryDataQueueHistory.MemoryDataQueueHistory.
Module B := MemoryDataQueueDataChecker.MemoryDataQueueDataChecker.
Module D := MemoryDataQueueDataCapture.MemoryDataQueueDataCapture.
Module RAM := MemoryDataQueueDataRAM.MemoryDataQueueDataRAM.
(* StoreAddress identifies the control path shared with the data RAM.
   The data cell itself is read from memory 10993. *)
Definition supported choices inputs :=
 exists a b word, Q.trace StoreAddress choices inputs (D.source a b word) (B.decoded a b word).
Section Runtime.
Variables (choices:F.invalid_choices) (a b:bool) (word:bits).
Local Notation value := (D.sent a b word).
Local Notation source := (D.source a b word).
Local Notation destination := (B.decoded a b word).
Local Notation recorded := (D.recorded a b word).
Definition observation states :=
 exists state, C.state_at [::] states = Some state /\
 destination (C.current_values state) /\ is_zero (Store.acc 11610%num (C.current_values state)) = false /\
 Store.acc 10681%num (C.current_values state) = value.
Definition inv start sent total n states :=
 (start < n -> n <= sent -> exists state,
    C.state_at [::] states = Some state /\ recorded (C.next_registers state)) /\
 (sent < n -> n < total -> RAM.cell (previous_ram states) = value) /\
 (n = total -> observation states).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Theorem run inputs result : generated_lo_run choices inputs = Some result ->
 Q.trace StoreAddress choices inputs source destination -> observation (C.final_state result).
Proof.
 move=> Run [j [m [Order [Bound Along]]]]. set total := R.input_count inputs in Bound.
 have Init sample states :
   R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
   inv j m total 0 states.
 { move=> _. split; first by rewrite ltn0. split; first by rewrite ltn0.
   move=> Empty. rewrite -Empty ltn0 in Bound. discriminate. }
 have Step k prev sample states : k < total -> inv j m total k prev ->
   R.eval_module choices (F.Cycle k) 1 [::lo_module_0] 0%num [::] prev sample false = Some states ->
   Q.packet StoreAddress source destination j m total (F.Cycle k) states -> inv j m total k.+1 states.
 { move=> Lt [Prior [Buffered _]] Eval Agree.
   have [v _] := successful_edge_view _ _ _ _ _ Eval.
   have [Capture [Wait [Enqueue [Idle Last]]]] := Agree _ (view_root v).
   have Held : j < k -> k <= m -> recorded (lane_store v).
   { move=> Live Before. have [old [Root Saved]] := Prior Live Before. exact (D.carry v a b word old Root Saved). }
   split.
   - move=> Live Before. exists (view_state v). split; first exact (view_root v).
     have /orP [Eq|Earlier] : (j == k) || (j < k) by rewrite -leq_eqVlt.
     + apply (D.save v a b word). apply Capture. exact (Logic.eq_sym (eqP Eq)).
     + have [IdleCapture|Refresh] := Wait Earlier Before.
       * exact (D.keep v a b word IdleCapture (Held Earlier (ltnW Before))).
       * exact (D.save v a b word Refresh).
   - split.
     + move=> Live More. unfold previous_ram. rewrite (view_root v).
       have /orP [Eq|Earlier] : (m == k) || (m < k) by rewrite -leq_eqVlt.
       * have E := eqP Eq. have [[Rsp [Nr Wr]] Fire] := Enqueue (Logic.eq_sym E).
         have Signal := D.emit v a b word (Held ltac:(by rewrite -E) ltac:(by rewrite E)) Rsp Nr Wr.
         by rewrite (RAM.update v Eval true Fire) Signal /D.sent fitted_twice.
       * rewrite (RAM.update v Eval false (Idle Earlier More)). exact (Buffered Earlier Lt).
     + move=> End. have [Pop [Active Dst]] := Last End.
       have [te Snap] := snapshot v Eval. have Full := nonempty Snap StoreAddress Pop.
       have Earlier : m < k by rewrite -End in Bound.
       exists (view_state v). split; first exact (view_root v). split; first exact Dst.
       split; first exact Active. change (is_zero (Store.acc 10976%num (C.current_values (view_state v))) = true) in Full.
       have Read:=RAM.old_value v Eval. unfold lane_store in Read.
       by rewrite (B.mux_value Snap) Full Read (Buffered Earlier Lt) /D.sent fitted_twice. }
 have [_ [_ Final]] := PrefixInvariant.PrefixInvariant.run choices inputs result
   (Q.packet StoreAddress source destination j m total) (inv j m total) Init Step Run Along.
 exact (Final Logic.eq_refl).
Qed.
End Runtime.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Theorem verified choices inputs result :
 generated_lo_run choices inputs = Some result -> supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_6_81 choices
    (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run [a [b [word Trace]]].
 have [prior [Root [Decode [Active Value]]]] := run choices a b word inputs result Run Trace.
 have [state [te Snap]] := CheckerSnapshot.CheckerSnapshot.observed choices inputs result Run.
 rewrite (CheckerSnapshot.CheckerSnapshot.root Snap) in Root. have Same := Some_inj Root. subst prior.
 exact (B.checked Snap a b word Decode Active Value).
Qed.
End StoreDataBuffered.
Definition store_data_buffered := StoreDataBuffered.supported.
Theorem store_data_from_queue choices inputs result :
 generated_lo_run choices inputs = Some result -> store_data_buffered choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_6_81 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof. exact (StoreDataBuffered.verified choices inputs result). Qed.
Print Assumptions store_data_from_queue.
Definition store_data_scope choices inputs :=
 store_data_bypass choices inputs \/ store_data_buffered choices inputs.
Theorem store_data_either_path choices inputs result :
 generated_lo_run choices inputs = Some result -> store_data_scope choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_6_81 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run [Flow|Stored].
 - exact (store_data_at_observation choices inputs result Run Flow).
 - exact (store_data_from_queue choices inputs result Run Stored).
Qed.
Print Assumptions store_data_either_path.
