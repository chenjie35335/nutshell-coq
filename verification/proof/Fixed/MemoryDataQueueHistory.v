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
Module MemoryDataQueueHistory.
Import ActualFlatEdgeView ActualRegisterLane MemoryDataBypass.MemoryDataBypass
 MemoryDataQueueMemory.MemoryDataQueueMemory MemoryDataQueuePorts.MemoryDataQueuePorts
 MemoryDataQueueEdge.MemoryDataQueueEdge.
Module H := MemoryDataHistory.MemoryDataHistory.
(* The writer pulse is do_enq after flow-through cancellation.
   No condition on do_enq is imposed on the final read cycle, so the
   observed head may be replaced on that same edge. Repeated source
   captures before enqueue are permitted and use the same save theorem. *)
Import MemoryDataQueueDequeue.MemoryDataQueueDequeue.
Definition response f s :=
 is_zero (Store.acc 1808%num s) = false /\
 (if is_load f then is_zero (Store.acc 13%num s) = false
  else is_zero (Store.acc 13%num s) /\ is_zero (Store.acc 11%num s) = false).
Definition packet f (source destination:Store.t -> Prop) start sent total (phase:F.formal_phase) states :=
 match phase with
 | F.Initial => True
 | F.Cycle k => forall state, C.state_at [::] states = Some state ->
  let s := C.current_values state in
   (k = start -> source s) /\
   (start < k -> k < sent -> H.quiet s \/ source s) /\
   (k = sent -> response f s /\ Store.acc (fire f) s = [::true]) /\
   (sent < k -> k.+1 < total -> Store.acc (fire f) s = [::false]) /\
   (k.+1 = total ->
      Store.acc (pop f) s = [::true] /\ is_zero (Store.acc 11610%num s) = false /\ destination s)
 end.
Definition trace f choices inputs source destination :=
 exists start sent, start < sent /\ sent.+1 < R.input_count inputs /\
 LoFormalVerification.LoFormalVerification.assumptions_along generated_lo_circuit choices inputs
   (packet f source destination start sent (R.input_count inputs)).
Section Runtime.
Variables (f:field) (choices:F.invalid_choices) (source destination recorded:Store.t -> Prop)
 (value:bits).
Hypothesis save : forall phase prev input states (v:edge_view choices phase prev input states),
 source (lane_store v) -> recorded (C.next_registers (view_state v)).
Hypothesis keep : forall phase prev input states (v:edge_view choices phase prev input states),
 H.quiet (lane_store v) -> recorded (lane_store v) -> recorded (C.next_registers (view_state v)).
Hypothesis carry : forall phase prev input states (v:edge_view choices phase prev input states) old,
 C.state_at [::] prev = Some old -> recorded (C.next_registers old) -> recorded (lane_store v).
Hypothesis emit : forall phase prev input states (v:edge_view choices phase prev input states),
 recorded (lane_store v) -> response f (lane_store v) ->
 Store.acc (report (link f)) (lane_store v) = value.
Definition observation states :=
 exists state, C.state_at [::] states = Some state /\
 destination (C.current_values state) /\ is_zero (Store.acc 11610%num (C.current_values state)) = false /\
 Store.acc (left_source (path (link f))) (C.current_values state) = C.fit (Fuint (size_of (link f))) value.
Definition inv start sent total n states :=
 (start < n -> n <= sent -> exists state,
    C.state_at [::] states = Some state /\ recorded (C.next_registers state)) /\
 (sent < n -> n < total -> cell f (previous_ram states) = C.fit (Fuint (size_of (link f))) value) /\
 (n = total -> observation states).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Theorem run inputs result : generated_lo_run choices inputs = Some result ->
 trace f choices inputs source destination -> observation (C.final_state result).
Proof.
 move=> Run [j [m [Order [Bound Along]]]]. set total := R.input_count inputs in Bound.
 have Init sample states :
   R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
   inv j m total 0 states.
 { move=> _. split; first by rewrite ltn0. split; first by rewrite ltn0.
   move=> Empty. rewrite -Empty ltn0 in Bound. discriminate. }
 have Step k prev sample states : k < total -> inv j m total k prev ->
   R.eval_module choices (F.Cycle k) 1 [::lo_module_0] 0%num [::] prev sample false = Some states ->
   packet f source destination j m total (F.Cycle k) states -> inv j m total k.+1 states.
 { move=> Lt [Prior [Buffered _]] Eval Agree.
   have [v _] := successful_edge_view _ _ _ _ _ Eval.
   have [Capture [Wait [Enqueue [Idle Last]]]] := Agree _ (view_root v).
   have Held : j < k -> k <= m -> recorded (lane_store v).
   { move=> Live Before. have [old [Root Saved]] := Prior Live Before. exact (carry _ _ _ _ v old Root Saved). }
   split.
   - move=> Live Before. exists (view_state v). split; first exact (view_root v).
     have /orP [Eq|Earlier] : (j == k) || (j < k) by rewrite -leq_eqVlt.
     + apply (save _ _ _ _ v). apply Capture. exact (Logic.eq_sym (eqP Eq)).
     + have [IdleCapture|Refresh] := Wait Earlier Before.
       * exact (keep _ _ _ _ v IdleCapture (Held Earlier (ltnW Before))).
       * exact (save _ _ _ _ v Refresh).
   - split.
     + move=> Live More. unfold previous_ram. rewrite (view_root v).
       have /orP [Eq|Earlier] : (m == k) || (m < k) by rewrite -leq_eqVlt.
       * have E := eqP Eq. have [Response Fire] := Enqueue (Logic.eq_sym E).
         have Signal := emit _ _ _ _ v (Held ltac:(by rewrite -E) ltac:(by rewrite E)) Response.
         by rewrite (update v Eval f true Fire) Signal.
       * rewrite (update v Eval f false (Idle Earlier More)). exact (Buffered Earlier Lt).
     + move=> End. have [Pop [Active Dst]] := Last End.
       have [te Snap] := snapshot v Eval. have Full := nonempty Snap f Pop.
       have Earlier : m < k by rewrite -End in Bound.
       exists (view_state v). split; first exact (view_root v). split; first exact Dst.
       split; first exact Active. change (Store.acc (left_source (path (link f))) (lane_store v) = C.fit (Fuint (size_of (link f))) value).
       by rewrite (from_ram v Eval f Full) (Buffered Earlier Lt) fitted_twice. }
 have [_ [_ Final]] := PrefixInvariant.PrefixInvariant.run choices inputs result
   (packet f source destination j m total) (inv j m total) Init Step Run Along.
 exact (Final Logic.eq_refl).
Qed.
Theorem checked inputs result : generated_lo_run choices inputs = Some result ->
 trace f choices inputs source destination ->
 (forall state te, CheckerSnapshot.CheckerSnapshot.snapshot choices (R.observation_phase inputs)
     (C.final_state result) state te -> destination (C.current_values state) ->
   is_zero (Store.acc 11610%num (C.current_values state)) = false ->
   Store.acc (right_source (path (link f))) (C.current_values state) = value) ->
 CheckerRows.CheckerRows.property (target (path (link f))) choices
    (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run History Ref.
 have [prior [Root [Dest [Active Value]]]] := run inputs result Run History.
 have [state [te Snap]] := CheckerSnapshot.CheckerSnapshot.observed choices inputs result Run.
 rewrite (CheckerSnapshot.CheckerSnapshot.root Snap) in Root. have Same := Some_inj Root. subst prior.
 apply (from_sources Snap (path (link f))).
 - rewrite routes_include. apply List.in_or_app. right. apply List.in_map. exact (linked f).
 - move=> _. rewrite Value (Ref _ _ Snap Dest Active). unfold size_of. by rewrite fitted_twice.
Qed.
End Runtime.
End MemoryDataQueueHistory.
