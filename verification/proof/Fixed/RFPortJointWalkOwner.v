From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution RFPortJointNoA LSUIdleHistory LSUResponseRegister RFPortJointBusyStep RFPortJointBusyOrigin.
From NutFixed Require Import RFPortJointBusyHistory RFPortJointClearStep.
From NutFixed Require Import RFPortJointWalkOrigin.
Module RFJointWalkOwner.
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
Theorem seen :
 forall xs rest previous phase sample states (v:edge_view choices phase previous sample states),
 P.samples inputs=xs++rest -> ProtocolRun.execute choices start xs previous ->
 Store.acc 80153%num (lane_store v)=zeros 3 -> Store.acc 80458%num (lane_store v)=[::true;false] -> resident (lane_store v).
Proof.
 elim/last_ind=>[|xs i IH] rest prev phase sample states w Split Trace Current Busy.
 - change (Some start=Some prev) in Trace. injection Trace as Eq. subst prev.
   have [old [Root [_ Init0]]]:=LSUResponseRegister.LSUResponseRegister.initialized choices _ _ Init.
   rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w old Root) Init0 in Busy. discriminate Busy.
 - have Full:P.samples inputs=xs++i::rest by rewrite Split -cats1 -catA.
   have [before [Earlier Eval]]:=ProtocolRun.split_last choices start xs i prev Trace.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)) in Busy.
   have Next:pending (C.next_registers (view_state v)).
   { unfold pending. rewrite Busy. discriminate. }
   have Prior:=IH (i::rest) before _ _ _ v Full Earlier.
   have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) before i prev v Init Along Full Earlier.
   have [_ [_ SC]]:=RFJointNoA.actual choices inputs start xs (i::rest) before i prev v Init Along Full Earlier.
   have [PF Old]:=RFJointWalkOrigin.predecessor choices _ start xs _ _ _ _ v Init Earlier Busy.
   exact (RFJointClearStep.keep v w _ _ _ Init Earlier Next (fun H=>Prior Idle (Old H)) Idle SC PF Current).
Qed.
End Prefix.
Print Assumptions seen.
End RFJointWalkOwner.
