From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualReferenceReset ReferenceArchitecturalPCStep
 FrontendIMCLegalStrictJointRun ReferenceFrontendIMCLegalReturnExclusion.
From NutProof Require IMCExceptionReferenceParity IMCExceptionReferenceStrictRun.
Module IMCExceptionReferenceParityRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionReferenceParity.IMCExceptionReferenceParity.
Import ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.
Local Opaque lo_module_0_stmts Store.acc TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.

Lemma adjacent {choices p0 p1 older i0 s0 i1 s1}
 (before:edge_view choices p0 older i0 s0)(after:edge_view choices p1 s0 i1 s1) :
 Store.acc 14718%num(lane_store after)=
 Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(view_state before)).
Proof. by rewrite (actual_pc_two_views _ _ _ _ _ _ _ _ before after) (actual_next before). Qed.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).

Lemma step current records :
 run current records ->
 (0<cycle choices current -> even (Store.acc 14718%num(lane_store(actual choices current)))) ->
 even (Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(view_state(actual choices current)))).
Proof.
 move=>Run Prior.
 have Protocol:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_core_word
   choices initial whole current records Startup Run.
 case E:(cycle choices current==0).
 - rewrite (actual_next (actual choices current))
     (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices current))
     Protocol E. reflexivity.
 have Positive:0<cycle choices current by rewrite lt0n E.
 have PC:=Prior Positive.
 have Reset:is_zero(Store.acc 8902%num(lane_store(actual choices current)))=true.
 { by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices current))
     Protocol E. }
 case Valid:(is_zero(Store.acc 9772%num(lane_store(actual choices current)))).
 - rewrite (ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority
             (actual choices current)) Reset Valid. exact PC.
 case Quiet:(is_zero(Store.acc 14810%num(lane_store(actual choices current))));last first.
 { rewrite (IMCExceptionReferenceStrictRun.IMCExceptionReferenceStrictRun.machine_successor
    choices reset_sample initial whole Init Legal Startup current records Run Positive Valid Quiet).
   reflexivity. }
 have [_ Word]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point
   choices reset_sample initial whole Init Legal current records Run.
 have [OffS OffM]:=ReferenceFrontendIMCLegalReturnExclusion.ReferenceFrontendIMCLegalReturnExclusion.no_returns
    (actual choices current) (Word Valid) Valid.
 exact(ordinary_even (actual choices current) Reset Valid Quiet PC OffS OffM).
Qed.

Theorem current_even current records :
 run current records -> 0<cycle choices current ->
 even (Store.acc 14718%num(lane_store(actual choices current))).
Proof.
 move=>Run. induction Run as [reset_inputs i st view Begin Eval Prefix Trace|
    before after records Past IH Link Eval].
 - cbn [point_of cycle]. by move=>Bad;discriminate Bad.
 - have Next:=step before records Past IH.
   destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   move=>_. cbn [point_of actual] in Next |- *.
   rewrite (adjacent v0 v1). exact Next.
Qed.
End Run.
Print Assumptions current_even.
End IMCExceptionReferenceParityRun.
