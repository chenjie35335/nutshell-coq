From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 LSUResponseOutput LSUResponseHistory LSUResponseFire.
Module LSUResponseTiming.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Section Runtime.
Context (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state) (xs:seq C.sample) phase previous sample states
 (view:edge_view choices phase previous sample states).
Hypothesis Init : R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start.
Hypothesis Trace : ProtocolRun.execute choices start xs previous.
Hypothesis PF : Store.acc 80464%num (lane_store view) = [::false].
Hypothesis LMA : Store.acc 80187%num (lane_store view) = [::false].
Hypothesis SMA : Store.acc 80186%num (lane_store view) = [::false].
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem wide :
 Store.acc 80519%num (lane_store view) = [::false] ->
 Store.acc 80472%num (lane_store view) = [::true] ->
 Store.acc 1808%num (lane_store view) = [::true].
Proof.
 move=> Part Live.
 have [Valid [Ready State]] := LSUResponseOutput.LSUResponseOutput.normal
 choices init start xs phase previous sample states view false Init Trace PF LMA SMA Part Live.
 exact (LSUResponseFire.LSUResponseFire.response view Valid Ready).
Qed.
Theorem narrow :
 Store.acc 80519%num (lane_store view) = [::true] ->
 Store.acc 80472%num (lane_store view) = [::true] ->
 exists prefix input before
 (prior:edge_view choices (F.Cycle (size prefix)) before input previous),
 xs = rcons prefix input /\ ProtocolRun.execute choices start prefix before /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::]
 before input false = Some previous /\
 Store.acc 1808%num (lane_store prior) = [::true].
Proof.
 move=> Part Live.
 have State := LSUResponseOutput.LSUResponseOutput.normal
 choices init start xs phase previous sample states view true Init Trace PF LMA SMA Part Live.
 have [prefix [input [before [prior [Split [Earlier [Eval [Wait [Valid [Ready Partial]]]]]]]]]] :=
 LSUResponseHistory.LSUResponseHistory.narrow choices init start xs phase previous sample states view Init Trace State.
 exists prefix,input,before,prior.
 split; first exact Split. split; first exact Earlier. split; first exact Eval.
 exact (LSUResponseFire.LSUResponseFire.response prior Valid Ready).
Qed.
End Runtime.
Print Assumptions wide.
Print Assumptions narrow.
End LSUResponseTiming.
