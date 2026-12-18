From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.

From NutFixed Require Import UpdatedStatic TLBExecution PrefixInvariant.

Module MemoryDataHistory.
Import ActualFlatEdgeView ActualRegisterLane.

(* Capture at a particular request. Hold for any number of intervening
   clocks. The terminal condition describes the response and decode. *)
Definition quiet s :=
 is_zero (Store.acc 2%num s) /\ is_zero (Store.acc 1835%num s) /\
 is_zero (Store.acc 1852%num s).
Definition issue (read:bool) s :=
 is_zero (Store.acc 2%num s) /\
 if read then is_zero (Store.acc 1835%num s) = false
 else is_zero (Store.acc 1835%num s) /\ is_zero (Store.acc 1852%num s) = false.
Definition response (read:bool) s :=
 is_zero (Store.acc 1808%num s) = false /\
 (if read then is_zero (Store.acc 13%num s) = false
  else is_zero (Store.acc 13%num s) /\ is_zero (Store.acc 11%num s) = false) /\
 is_zero (Store.acc (if read then 11046%num else 10976%num) s) = false /\
 is_zero (Store.acc 11610%num s) = false.
(* Repeated source captures preserve the same recorded value as well.
   Waiting cycles need not suppress an otherwise unchanged request. *)
Definition packet (source destination:Store.t -> Prop) start total (phase:F.formal_phase) states :=
 match phase with
 | F.Initial => True
 | F.Cycle k => forall state, C.state_at [::] states = Some state ->
   (k = start -> source (C.current_values state)) /\
   (start < k -> k.+1 < total ->
      quiet (C.current_values state) \/ source (C.current_values state)) /\
   (k.+1 = total -> destination (C.current_values state))
 end.
Definition trace choices inputs source destination :=
 exists start, start.+1 < R.input_count inputs /\
 LoFormalVerification.LoFormalVerification.assumptions_along generated_lo_circuit choices inputs
   (packet source destination start (R.input_count inputs)).

Section Runtime.
Variables (choices:F.invalid_choices) (source destination recorded:Store.t -> Prop).
Hypothesis save : forall phase prev input states (v:edge_view choices phase prev input states),
 source (lane_store v) -> recorded (C.next_registers (view_state v)).
Hypothesis keep : forall phase prev input states (v:edge_view choices phase prev input states),
 quiet (lane_store v) -> recorded (lane_store v) -> recorded (C.next_registers (view_state v)).
Hypothesis carry : forall phase prev input states (v:edge_view choices phase prev input states) old,
 C.state_at [::] prev = Some old -> recorded (C.next_registers old) -> recorded (lane_store v).
Definition observation states :=
 exists phase prev input (v:edge_view choices phase prev input states),
   recorded (lane_store v) /\ destination (lane_store v).
Definition inv start total n states :=
 (start < n -> n < total -> exists state,
    C.state_at [::] states = Some state /\ recorded (C.next_registers state)) /\
 (n = total -> observation states).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Theorem run inputs result :
 generated_lo_run choices inputs = Some result ->
 trace choices inputs source destination -> observation (C.final_state result).
Proof.
 move=> Run [j [Bound Along]]. set total := R.input_count inputs in Bound.
 have Init sample states :
   R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
   inv j total 0 states.
 { move=> _. split; first by rewrite ltn0.
   move=> Empty. rewrite -Empty ltn0 in Bound. discriminate. }
 have Step k prev sample states : k < total -> inv j total k prev ->
   R.eval_module choices (F.Cycle k) 1 [::lo_module_0] 0%num [::] prev sample false = Some states ->
   packet source destination j total (F.Cycle k) states -> inv j total k.+1 states.
 { move=> Lt [Prior _] Eval Agree.
   have [v _] := successful_edge_view _ _ _ _ _ Eval.
   have [Capture [Wait Last]] := Agree _ (view_root v).
   have Held : j < k -> recorded (lane_store v).
   { move=> Live. have [old [Root Saved]] := Prior Live Lt. exact (carry _ _ _ _ v old Root Saved). }
   split.
   - move=> Live More. exists (view_state v). split; first exact (view_root v).
     have /orP [Eq|Earlier] : (j == k) || (j < k) by rewrite -leq_eqVlt.
     + apply (save _ _ _ _ v). apply Capture. exact (Logic.eq_sym (eqP Eq)).
     + have [Idle|Refresh] := Wait Earlier More.
       * exact (keep _ _ _ _ v Idle (Held Earlier)).
       * exact (save _ _ _ _ v Refresh).
   - move=> End. exists (F.Cycle k), prev, sample, v. split; last exact (Last End).
     apply Held. rewrite -End in Bound. exact Bound. }
 have [_ Final] := PrefixInvariant.PrefixInvariant.run choices inputs result
   (packet source destination j total) (inv j total) Init Step Run Along.
 exact (Final Logic.eq_refl).
Qed.
End Runtime.
End MemoryDataHistory.
