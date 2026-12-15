From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionAccessUnit IMCExceptionAccessNoMis IMCExceptionIFaultRun
 IMCExceptionSystemBreakRun IMCExceptionReachedPacket IMCExceptionCursorLedger.
Module IMCExceptionAccessTvalRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Local Opaque Store.acc TE.vtyp lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation adjacent := (link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole).

Theorem active_inputs ex before after records :
 run ex records -> adjacent ex before -> adjacent before after ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 is_zero(Store.acc 43130%num(wires ex))=true /\
 (is_zero(Store.acc 41530%num(wires ex))=false ->
  Store.acc 44938%num(wires ex)=zeros 3 ->
  Store.acc 41573%num(wires ex)=[::Store.acc 7967%num(wires ex) == from_nat 3 1] ->
  is_zero(Store.acc 43598%num(wires ex))=true).
Proof.
 move=>History L0 L1 Valid.
 have [owner [_ [_ [Slot _]]]]:=IMCExceptionSystemBreakRun.IMCExceptionSystemBreakRun.observed_packet
    choices initial whole ex before after L0 L1 Valid.
 have [id [source [Reached [Capture [_ [[Unit _] Fields]]]]]]:=
   IMCExceptionReachedPacket.IMCExceptionReachedPacket.reached choices samples initial Init ex records owner History Slot.
 destruct Capture as [old [sample [past [origins [v [_ [Same _]]]]]]].
 subst source.
 have Clear:=IMCExceptionIFaultRun.IMCExceptionIFaultRun.reached_zero
   choices reset_sample initial whole id (lane_store v) Init Reached.
 split.
 - exact(IMCExceptionAccessUnit.IMCExceptionAccessUnit.instruction_clear
      v (actual choices ex) Clear (Fields 3 Logic.eq_refl)).
 - move=>Access Idle Port.
   have Csr:=IMCExceptionAccessUnit.IMCExceptionAccessUnit.access_unit
     v (actual choices ex) Unit (Fields 14 Logic.eq_refl) Access.
   exact(IMCExceptionAccessNoMis.IMCExceptionAccessNoMis.csr_dispatch (actual choices ex) Idle Port Csr).
Qed.
End Run.
Print Assumptions active_inputs.
End IMCExceptionAccessTvalRun.
