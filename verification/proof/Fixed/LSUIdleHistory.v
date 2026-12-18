From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution RFPortJointNoA LSUIdleRegister LSUIdleStep.
Module LSUIdleHistory.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module P := LoRunPrefixSamples.LoRunPrefixSamples.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem prefix choices inputs start :
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 forall xs rest previous, P.samples inputs = cat xs rest ->
 ProtocolRun.execute choices start xs previous ->
 exists state, C.state_at [::] previous = Some state /\
 Store.acc 80153%num (C.next_registers state) = zeros 3.
Proof.
 move=> Init Along. elim/last_ind => [|xs sample IH] rest previous Split Trace.
 - have [state [Root [_ Zero]]] := LSUIdleRegister.LSUIdleRegister.initialized choices _ _ Init.
   change (Some start = Some previous) in Trace. injection Trace as Same. subst previous.
   exists state. exact (conj Root Zero).
 - have PriorSplit : P.samples inputs = cat xs (sample::rest).
   { by rewrite Split -cats1 -catA. }
   have [before [Before Eval]] := ProtocolRun.split_last choices start xs sample previous Trace.
   have [old [Root Saved]] := IH (sample::rest) before PriorSplit Before.
   have [view _] := successful_edge_view _ _ _ _ _ Eval.
   have Idle : Store.acc 80153%num (lane_store view) = zeros 3
    by rewrite (LSUIdleRegister.LSUIdleRegister.current_carry view old Root) Saved.
   have NoA := RFPortJointNoA.RFJointNoA.actual choices inputs start xs (sample::rest)
    before sample previous view Init Along PriorSplit Before.
   have [Next _] := LSUIdleStep.LSUIdleStep.transition view Idle NoA.
   exists (view_state view). exact (conj (view_root view) Next).
Qed.
Theorem observed choices inputs start xs rest previous sample states
 (view:edge_view choices (F.Cycle (size xs)) previous sample states) :
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 P.samples inputs = cat xs rest -> ProtocolRun.execute choices start xs previous ->
 Store.acc 80153%num (lane_store view) = zeros 3 /\ Store.acc 80126%num (lane_store view) = [::true].
Proof.
 move=> Init Along Split Trace.
 have [old [Root Saved]] := prefix choices inputs start Init Along xs rest previous Split Trace.
 have Idle : Store.acc 80153%num (lane_store view) = zeros 3
 by rewrite (LSUIdleRegister.LSUIdleRegister.current_carry view old Root) Saved.
 have NoA := RFPortJointNoA.RFJointNoA.actual choices inputs start xs rest previous sample states
 view Init Along Split Trace.
 split; first exact Idle. exact (proj2 (LSUIdleStep.LSUIdleStep.transition view Idle NoA)).
Qed.
Print Assumptions prefix.
Print Assumptions observed.
End LSUIdleHistory.
