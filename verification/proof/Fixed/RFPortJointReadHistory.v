From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution RFPortJointNoA LSUIdleHistory LSUResponseRegister RFPortJointBusyStep RFPortJointBusyOrigin.
From NutFixed Require Import PCPortRegisters MemoryReportFlagStep CSRPortIssueRegisters CSRPortIssueCapture
 RFPortLoadReference RFPortLoadHistoryControl RFPortJointReadOperation RFPortJointReadReset RFPortJointReadPrior
 RFPortJointReadFlag RFPortJointBusyHistory RFPortJointClearHistory.
Module RFJointReadHistory.
Export SharedCircuitAliases.ExportCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module P:=LoRunPrefixSamples.LoRunPrefixSamples.
Import ActualFlatEdgeView ActualRegisterLane RFJointReadPrior.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Variable result:C.execution.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Page:RFJointClearHistory.page_ok choices inputs start.
Variable op:ReferenceLoads.operation.
Definition responses:=
 forall xs rest prev sample states
   (v:edge_view choices (F.Cycle (size xs)) prev sample states),
 P.samples inputs=xs++sample::rest -> ProtocolRun.execute choices start xs prev ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev sample false=Some states ->
 waiting (C.next_registers (view_state v)) ->
 Store.acc 8366%num (lane_store v)=RFLoadControl.tagbits op ->
 RFJointReadFlag.paired (lane_store v).
Hypothesis Response:responses.
Theorem marked :
 forall xs rest previous phase sample states (w:edge_view choices phase previous sample states),
 P.samples inputs=xs++rest -> ProtocolRun.execute choices start xs previous ->
 waiting (lane_store w) -> Store.acc 8366%num (lane_store w)=RFLoadControl.tagbits op ->
 Store.acc 13%num (lane_store w)=[::true].
Proof.
 elim/last_ind=> [|xs i IH] rest prev phase sample states w Split Trace Wait Op.
 - change (Some start=Some prev) in Trace. injection Trace as Eq. subst prev.
   have [old [Root [_ Zero]]]:=LSUResponseRegister.LSUResponseRegister.initialized choices _ _ Init.
   have Busy:=busy _ Wait. exfalso. apply Busy.
   by rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w old Root) Zero.
 - have Full:P.samples inputs=xs++i::rest by rewrite Split -cats1 -catA.
   have [before [Earlier Eval]]:=ProtocolRun.split_last choices start xs i prev Trace.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   have Next:waiting (C.next_registers (view_state v)).
   { unfold waiting in Wait |- *.
     by rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)) in Wait. }
   have Busy:=busy _ Next.
   have Reset:=RFJointReadReset.normal choices inputs result start xs rest _ _ _ v Run Init Full Earlier Eval Busy.
   have Clear:=RFJointClearHistory.no_abort choices inputs start Init Along Page.
   have [_ Hold]:=RFJointBusyHistory.held choices inputs start Init Along Clear xs rest _ _ _ v _ _ _ w Full Earlier Eval (busy _ Wait).
   have Tag:Store.acc 8366%num (lane_store v)=RFLoadControl.tagbits op.
   { exact (Logic.eq_trans (Logic.eq_sym (Hold CSRPortIssueRegisters.CSRPortIssueRegisters.Func)) Op). }
   have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) before i prev v Init Along Full Earlier.
   have Issue: Store.acc 80196%num (lane_store v)=[::true] -> Store.acc 1835%num (lane_store v)=[::true].
   { move=> Valid. exact (proj1 (RFJointReadOperation.command (PCPortRegisters.PCPortRegisters.snap v) op Valid Idle Tag)). }
   have Prev:waiting (lane_store v) -> Store.acc 13%num (lane_store v)=[::true].
   { move=> P0. exact (IH (i::rest) _ _ _ _ v Full Earlier P0 Tag). }
   have Flag:=RFJointReadFlag.advance choices _ start xs _ _ _ _ v Init Earlier Reset Next Issue Prev
      (Response xs rest _ _ _ v Full Earlier Eval Next Tag).
   exact (Logic.eq_trans (MemoryReportFlagStep.MemoryReportFlagStep.current_carry w true _ (view_root v)) Flag).
Qed.
End Prefix.
Print Assumptions marked.
End RFJointReadHistory.
