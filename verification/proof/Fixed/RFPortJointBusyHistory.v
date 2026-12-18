From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution RFPortJointNoA LSUIdleHistory LSUResponseRegister RFPortJointBusyStep RFPortJointBusyOrigin.
Module RFJointBusyHistory.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module P := LoRunPrefixSamples.LoRunPrefixSamples.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Import RFJointBusyStep RFJointBusyOrigin.
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
(* Only steps that leave a transaction outstanding are subject to the
   abort check. No initial occupancy, issue or write data is assumed. *)
Definition no_abort:=
 forall xs rest prev sample states
   (v:edge_view choices (F.Cycle (size xs)) prev sample states),
 P.samples inputs=xs++sample::rest -> ProtocolRun.execute choices start xs prev ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev sample false=Some states ->
 pending (C.next_registers (view_state v)) -> regular (lane_store v).
Hypothesis Clear:no_abort.
Theorem seen :
 forall xs rest previous phase sample states (v:edge_view choices phase previous sample states),
 P.samples inputs=xs++rest -> ProtocolRun.execute choices start xs previous ->
 pending (lane_store v) -> owner (lane_store v).
Proof.
 elim/last_ind=>[|xs i IH] rest prev phase sample states w Split Trace Busy.
 - change (Some start=Some prev) in Trace. injection Trace as Eq. subst prev.
   have [old [Root [_ Init0]]]:=LSUResponseRegister.LSUResponseRegister.initialized choices _ _ Init.
   exfalso. apply Busy. by rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w old Root) Init0.
 - have Full:P.samples inputs=xs++i::rest by rewrite Split -cats1 -catA.
   have [before [Earlier Eval]]:=ProtocolRun.split_last choices start xs i prev Trace.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   have Next:pending (C.next_registers (view_state v)).
   { unfold pending in Busy. by rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)) in Busy. }
   have Prior:=IH (i::rest) before _ _ _ v Full Earlier.
   have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) before i prev v Init Along Full Earlier.
   have [_ [_ SC]]:=RFJointNoA.actual choices inputs start xs (i::rest) before i prev v Init Along Full Earlier.
   have Reg:=Clear xs rest _ _ _ v Full Earlier Eval Next.
   exact (proj1 (proj2 (proj2 (transfer v w _ _ _ Init Earlier Next Prior Idle SC Reg)))).
Qed.
Theorem held xs rest prev i states (v:edge_view choices (F.Cycle (size xs)) prev i states)
 phase j final (w:edge_view choices phase states j final):
 P.samples inputs=xs++i::rest -> ProtocolRun.execute choices start xs prev ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev i false=Some states ->
 pending (lane_store w) ->
 Store.acc 8924%num (lane_store v)=[::false] /\ preserved (lane_store v) (lane_store w).
Proof.
 move=> Split Exec Eval Busy. unfold pending in Busy.
 rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)) in Busy.
 have Prior:=seen xs (i::rest) _ _ _ _ v Split Exec.
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) prev i states v Init Along Split Exec.
 have [_ [_ SC]]:=RFJointNoA.actual choices inputs start xs (i::rest) prev i states v Init Along Split Exec.
 have Reg:=Clear xs rest _ _ _ v Split Exec Eval Busy.
 have [_ [Hold [_ Same]]]:=transfer v w _ _ _ Init Exec Busy Prior Idle SC Reg.
 exact (conj Hold Same).
Qed.
End Prefix.
Print Assumptions seen.
Print Assumptions held.
End RFJointBusyHistory.
