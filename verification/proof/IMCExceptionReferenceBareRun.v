From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCLegalReferenceMemoryNormalization.
From NutProof Require IMCExceptionStatusRun IMCExceptionReferenceBareMemory IMCExceptionReferenceOriginDefault.

Module IMCExceptionReferenceBareRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionReferenceOriginDefault.IMCExceptionReferenceOriginDefault.
Import IMCExceptionReferenceBareMemory.IMCExceptionReferenceBareMemory.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module TE.vtyp Store.acc.

(* A positive cycle includes both reference mode and SATP invariants.
   Return and CSR guards are excluded by actual frontend provenance. *)
Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] (head (LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole)
 true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Definition no_handler_at (s:Store.t) := forall id,List.In id guards -> is_zero (Store.acc id s)=true.
Theorem exact_positive current records :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 0<cycle choices current ->
 let view:=actual choices current in let s:=lane_store view in
 (is_zero(Store.acc 14810%num s)=false <->
 is_zero(Store.acc 9772%num s)=false /\
 ((exists i, is_zero(Store.acc (key i) s)=false /\ event_condition i s) \/
   jump_or_branch view=true \/ no_handler_at s)).
Proof.
 move=>Run Positive view s.
 have Machine:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine
   choices samples initial Init Legal Startup current records Run Positive.
 have Satp:=ReferenceSoftwareCSRIMCLegalStrictRun.ReferenceSoftwareCSRIMCLegalStrictRun.actual_zero
   choices _ initial whole Init Legal current records Run DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp.
 have Root:=IMCLegalReferenceMemoryNormalization.IMCLegalReferenceMemoryNormalization.actual_satp_root view Satp.
 rewrite (event_exact view Machine Root).
 case Valid:(is_zero(Store.acc 9772%num s));first by split;move=>[H _];discriminate.
 have [_ IM]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point
   choices _ initial whole Init Legal current records Run.
 have [R0 R1]:=ReferenceFrontendIMCLegalReturnExclusion.ReferenceFrontendIMCLegalReturnExclusion.no_returns
   view (IM Valid) Valid.
 have D:=ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_imc
   view (IM Valid) Valid.
 have [C0 [C1 [C2 [C3 [C4 C5]]]]]:=
    ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_no_csr view D.
 have Reduced: remainder view=(jump_or_branch view || default_event view).
 { unfold remainder,return_event,csr_event,enabled.
   rewrite R0 R1 C0 C1 C2 C3 C4 C5. by rewrite !orbF. }
 have Default: default_event view=true <-> no_handler_at s.
 { unfold default_event,enabled,no_handler_at.
   rewrite -(active_default view Valid). by case:(is_zero(Store.acc 22229%num s));split=>H. }
 rewrite Reduced. have Or: forall a b:bool, (a || b)=true <-> a=true \/ b=true.
 { exact Bool.orb_true_iff. }
 rewrite Or Default. reflexivity.
Qed.
End Run.
Print Assumptions exact_positive.
End IMCExceptionReferenceBareRun.
