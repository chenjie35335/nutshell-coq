From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaFrontendIMCLegalControls MisaReferenceClockEffects MisaOldStateFeedback
 IMStartupResetExecutionDomain ActualReferenceReset.
Module IMCExceptionMisaHistory.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import MisaOldStateFeedback.MisaOldStateFeedback.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module TE.vtyp Store.acc.
Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] (head (LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole)
 true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.

(* The initial register file precedes the startup edge. Every actual next
   state, including the reset edge, has the same MISA value. *)
Theorem constant_next current records :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Store.acc 9697%num(LoCircuit.LoCircuit.next_registers(view_state(actual choices current)))=
 MisaReferenceInitialValue.MisaReferenceInitialValue.initial.
Proof.
 move=>Run. induction Run as [reset_inputs i st view Begin Eval Prefix Trace|before after records Past IH Link Eval].
 - have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot choices initial whole _ _
     Startup (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first _ _ _ _ _ _ view Begin Eval Prefix Trace)
     Logic.eq_refl.
   cbn[point_of actual]in Hot|-*.
   by rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_next view)(ActualReferenceReset.ActualReferenceReset.reference_reset_equal view)Hot.
 - have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past Link Eval.
   have [_ NoneSelected]:=MisaFrontendIMCLegalControls.MisaFrontendIMCLegalControls.actual_point_controls
     choices _ initial whole Init Legal after _ Future.
   rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_next (actual choices after)) NoneSelected.
   case Reset:(is_zero(Store.acc 8902%num(lane_store(actual choices after))));last reflexivity.
   destruct Link as [k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[point_of actual]in IH|-*.
   unfold lane_store. rewrite(adjacent_reference _ _ _ _ _ _ _ _ v0 v1) IH. reflexivity.
Qed.

Theorem c_enabled current records :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 0<cycle choices current ->
 extract 2 2(Store.acc 14662%num(lane_store(actual choices current)))=[::true].
Proof.
 move=>Run Positive.
 destruct Run as [reset_inputs i st view Begin Eval Prefix Trace|before after records Past Link Eval].
 - discriminate Positive.
 - have Value:=constant_next before records Past.
   destruct Link as [k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[point_of actual]in Value|-*.
   rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_old v1). unfold lane_store. rewrite(adjacent_reference _ _ _ _ _ _ _ _ v0 v1)Value. reflexivity.
Qed.
End Run.
End IMCExceptionMisaHistory.
