From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRSoftwareWriteBaseZero
 ReferenceFrontendIMCLegalCSRChoice
 MisaNonCSRReferenceStep LoadSynchronizedReceiptExecution.
From NutProof Require IMCExceptionInstructionRun.
Module IMCExceptionSupervisorPorts.
Import ActualRegisterLane.ActualRegisterLane EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.

(* The DUT port and the reference decoder refer to their own pipeline
   stages. No equality between their validity or event signals is needed. *)
Theorem legal_ports choices reset_sample initial whole :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
  1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero (Store.acc 43804%num (lane_store (actual choices current)))=true /\
 (is_zero (Store.acc 9772%num (lane_store (actual choices current)))=false ->
  MisaNonCSRReferenceStep.MisaNonCSRReferenceStep.no_csr_instruction (lane_store (actual choices current))).
Proof.
 move=>Init Legal current records Run. split.
 - apply (CSRSoftwareWriteBaseZero.CSRSoftwareWriteBaseZero.actual_nonwrite_path (actual choices current)).
   exact (IMCExceptionInstructionRun.IMCExceptionInstructionRun.actual_nonwrite
     choices reset_sample initial whole Init Legal current records Run).
 - move=>Valid.
   have [_ IM]:=IMCExceptionInstructionRun.IMCExceptionInstructionRun.valid_imc_at_point
     choices reset_sample initial whole Init Legal current records Run.
   exact (ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_no_csr
     (actual choices current)
     (ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_imc
       (actual choices current) (IM Valid) Valid)).
Qed.
End IMCExceptionSupervisorPorts.
