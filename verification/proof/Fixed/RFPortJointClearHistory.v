From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution RFPortJointNoA LSUIdleHistory LSUResponseRegister RFPortJointBusyStep RFPortJointBusyOrigin.
From NutFixed Require Import RFPortJointBusyHistory RFPortJointClearStep.
Module RFJointClearHistory.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module P := LoRunPrefixSamples.LoRunPrefixSamples.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Import RFJointBusyStep RFJointBusyOrigin RFJointClearStep.
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
(* Only steps that leave a transaction outstanding are subject to the
   abort check. No initial occupancy, issue or write data is assumed. *)
Definition page_ok:=
 forall xs rest prev sample states
   (v:edge_view choices (F.Cycle (size xs)) prev sample states),
 P.samples inputs=xs++sample::rest -> ProtocolRun.execute choices start xs prev ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev sample false=Some states ->
 pending (C.next_registers (view_state v)) -> Store.acc 80464%num (lane_store v)=[::false].
Hypothesis Clear:page_ok.
Theorem seen :
 forall xs rest previous phase sample states (v:edge_view choices phase previous sample states),
 P.samples inputs=xs++rest -> ProtocolRun.execute choices start xs previous ->
 Store.acc 80153%num (lane_store v)=zeros 3 -> pending (lane_store v) -> resident (lane_store v).
Proof.
 elim/last_ind=>[|xs i IH] rest prev phase sample states w Split Trace Current Busy.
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
   have PF:=Clear xs rest _ _ _ v Full Earlier Eval Next.
   exact (RFJointClearStep.keep v w _ _ _ Init Earlier Next (Prior Idle) Idle SC PF Current).
Qed.
Theorem no_abort:RFJointBusyHistory.no_abort choices inputs start.
Proof.
 move=> xs rest prev i states v Split Exec Eval Busy.
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) prev i states v Init Along Split Exec.
 have Prior:=seen xs (i::rest) _ _ _ _ v Split Exec Idle.
 have This:=RFJointClearStep.source v _ _ _ Init Exec Busy Prior Idle.
 exact (RFJointClearStep.normal v This (Clear xs rest prev i states v Split Exec Eval Busy)).
Qed.
End Prefix.
Print Assumptions no_abort.
End RFJointClearHistory.
