From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution MemoryDataHistory
 MemoryReportFlagStep MemoryReportFlagBoolean MemoryReportSourceCases MemoryReportRequestHistory.
Module MemoryReportLatestHistory.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module H := MemoryDataHistory.MemoryDataHistory.
Import ActualFlatEdgeView ActualRegisterLane.
Local Notation flag := (MemoryReportFlagStep.MemoryReportFlagStep.reg).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
(* A request witness can only survive subsequent quiet reporter edges.
   Unlike an arbitrary earlier request, this records the latest capture. *)
Inductive latest (choices:F.invalid_choices) (read:bool) (start:C.circuit_state) :
 seq C.sample -> C.circuit_state -> Store.t -> Prop :=
| issued : forall xs sample previous after
 (view:edge_view choices (F.Cycle (size xs)) previous sample after),
 ProtocolRun.execute choices start xs previous ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::]
 previous sample false = Some after ->
 H.issue read (lane_store view) ->
 latest choices read start (rcons xs sample) after (lane_store view)
| retained : forall xs sample previous after packet
 (view:edge_view choices (F.Cycle (size xs)) previous sample after),
 latest choices read start xs previous packet ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::]
 previous sample false = Some after ->
 H.quiet (lane_store view) ->
 latest choices read start (rcons xs sample) after packet.
Section Runtime.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (read:bool)
 (recorded:Store.t -> Store.t -> Prop).
Hypothesis Capture : forall phase previous sample states (view:edge_view choices phase previous sample states),
 H.issue read (lane_store view) -> recorded (lane_store view) (C.next_registers (view_state view)).
Hypothesis Keep : forall packet phase previous sample states (view:edge_view choices phase previous sample states),
 H.quiet (lane_store view) -> recorded packet (lane_store view) -> recorded packet (C.next_registers (view_state view)).
Hypothesis Carry : forall packet phase previous sample states (view:edge_view choices phase previous sample states) old,
 C.state_at [::] previous = Some old -> recorded packet (C.next_registers old) -> recorded packet (lane_store view).
Theorem history init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall final state, ProtocolRun.execute choices start xs final -> C.state_at [::] final = Some state ->
 Store.acc (flag read) (C.next_registers state) = [::true] ->
 exists packet, latest choices read start xs final packet /\ recorded packet (C.next_registers state).
Proof.
 move=> Init. elim/last_ind: xs => [|xs sample IH] final state Trace Root Live.
 - have [old [At [_ Zero]]] := MemoryReportFlagBoolean.MemoryReportFlagBoolean.initialized read choices _ _ Init.
   change (Some start = Some final) in Trace. injection Trace as Same. subst final.
   rewrite Root in At. injection At as Same. subst old. rewrite Zero in Live. discriminate.
 - have [previous [Before Eval]] := ProtocolRun.split_last choices start xs sample final Trace.
   have [view _] := successful_edge_view _ _ _ _ _ Eval.
   have At := view_root view. rewrite Root in At. injection At as Same. subst state.
   have Cases := MemoryReportSourceCases.MemoryReportSourceCases.capture_or_hold
    choices read init start xs Init _ _ _ _ view Before Live.
   destruct Cases as [Source|[Quiet Held]].
   + exists (lane_store view). split; last exact (Capture _ _ _ _ view Source).
     exact (issued choices read start xs sample previous final view Before Eval Source).
   + have [old [bit [OldRoot Word]]] := MemoryReportFlagBoolean.MemoryReportFlagBoolean.prefix_bit
      choices read init start xs Init previous Before.
     have Current : Store.acc (flag read) (lane_store view) = [::bit]
      by rewrite (MemoryReportFlagStep.MemoryReportFlagStep.current_carry view read old OldRoot) Word.
     destruct bit; last (rewrite Current in Held; discriminate).
     have [packet [Found Saved]] := IH previous old Before OldRoot Word.
     exists packet. split; first exact (retained choices read start xs sample previous final packet view Found Eval Quiet).
     exact (Keep packet _ _ _ _ view Quiet (Carry packet _ _ _ _ view old OldRoot Saved)).
Qed.
Theorem origin init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 ProtocolRun.execute choices start xs previous -> Store.acc (flag read) (lane_store view) = [::true] ->
 exists packet, latest choices read start xs previous packet /\ recorded packet (lane_store view).
Proof.
 move=> Init phase previous sample states view Trace Live.
 have [old [bit [Root Word]]] := MemoryReportFlagBoolean.MemoryReportFlagBoolean.prefix_bit
 choices read init start xs Init previous Trace.
 have Current : Store.acc (flag read) (lane_store view) = [::bit]
 by rewrite (MemoryReportFlagStep.MemoryReportFlagStep.current_carry view read old Root) Word.
 destruct bit; last (rewrite Current in Live; discriminate).
 have [packet [Found Saved]] := history init start xs Init previous old Trace Root Word.
 exists packet. split; first exact Found.
 exact (Carry packet _ _ _ _ view old Root Saved).
Qed.
End Runtime.
Print Assumptions history.
Print Assumptions origin.
End MemoryReportLatestHistory.
