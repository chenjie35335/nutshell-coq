From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaReferenceModeInvariant ActualReferenceReset IMStartupResetExecutionDomain
 ReferenceSoftwareCSRIMCLegalStrictRun ReferenceSupervisorCSRIMCLegalZeroStep ReferencePCExactNextPriority.
From NutProof Require IMCExceptionReferenceTarget.
Module IMCExceptionReferenceStrictRun.
Import ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionReferenceTarget.IMCExceptionReferenceTarget.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.

(* The formal Initial evaluation leaves 9631 zero. The first hardware
   reset makes it RV64 on cycle 1. The proof does not require a trap
   exclusion or a choice of current instruction. *)
Theorem xlen_after_startup choices initial whole :
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution
   choices initial whole current records ->
 0<cycle choices current -> Store.acc 9631%num (lane_store (actual choices current))=from_nat 8 64.
Proof.
 move=>Startup current records Execution.
 induction Execution as[reset_inputs i st view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>Positive. discriminate Positive.
 - move=>Positive.
   have Reset:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_core_word
     choices initial whole before records Startup Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[point_of actual cycle] in Reset,IH |- *.
   rewrite (MisaReferenceModeInvariant.MisaReferenceModeInvariant.adjacent
     choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1)
     older i0 s0 i1 s1 v0 v1) (MisaReferenceModeInvariant.MisaReferenceModeInvariant.actual_next v0)
     (ActualReferenceReset.ActualReferenceReset.reference_reset_equal v0) Reset.
   destruct k as [|n];first reflexivity.
   rewrite (IH Logic.eq_refl). reflexivity.
Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma reference_mtvec :
 Store.acc 9681%num (lane_store view)=zeros 64 -> Store.acc 14658%num (lane_store view)=zeros 64.
Proof.
 move=>Current.
 have Field:=field_type view 9682%num (Fuint 64) ltac:(right;right;by left).
 have Alias:=lane_reference_connection view 9682%num 9681%num 64
   ltac:(ReferenceSoftwareCSRIMCLegalZeroStep.ReferenceSoftwareCSRIMCLegalZeroStep.member) Field.
 have E:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14658%num (@Eref VarOrder.T 9682%num)
   ltac:(ReferenceSoftwareCSRIMCLegalZeroStep.ReferenceSoftwareCSRIMCLegalZeroStep.member).
 have [_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in V.
 rewrite Field ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Alias Current in V.
 exact V.
Qed.
End Actual.

Theorem machine_successor choices reset_sample initial whole :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
   1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution
   choices initial whole current records ->
 0<cycle choices current ->
 let view:=actual choices current in
 is_zero (Store.acc 9772%num (lane_store view))=false ->
 is_zero (Store.acc 14810%num (lane_store view))=false ->
 Store.acc 9699%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 move=>Init Domain Startup current records Execution Positive view Valid Event.
 have Width:=xlen_after_startup choices initial whole Startup current records Execution Positive.
 have Mode:Store.acc 14551%num (lane_store view)=from_nat 8 64.
 { unfold view. rewrite MisaReferenceModeInvariant.MisaReferenceModeInvariant.actual_value Width. reflexivity. }
 have Zero:=ReferenceSoftwareCSRIMCLegalStrictRun.ReferenceSoftwareCSRIMCLegalStrictRun.actual_zero
    choices reset_sample initial whole Init Domain current records Execution.
 have Vector:=reference_mtvec view (Zero DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MTVec).
 have Machine:=ReferenceSupervisorCSRIMCLegalZeroStep.ReferenceSupervisorCSRIMCLegalZeroStep.delegation_zero
    view (Zero DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg).
 have Target:=machine_target_zero view Mode Vector Machine.
 have Reset:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
    choices initial whole current records Startup Execution Positive.
 rewrite (ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority view)
   (ActualReferenceReset.ActualReferenceReset.reference_reset_equal view) Valid Event.
 unfold view in Target |- *. by rewrite Reset Target.
Qed.
Print Assumptions xlen_after_startup.
Print Assumptions machine_successor.
End IMCExceptionReferenceStrictRun.
