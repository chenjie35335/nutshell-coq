From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMisalignmentException DUTLiveTrap DUTSoftwareCSRIMCLegalStrictRun SupervisorDelegationIMCLegalZero.
From NutProof Require IMCExceptionWriteback IMCExceptionFaultOwnerValid IMCExceptionTrapRedirect IMCExceptionTrapSatp IMCExceptionReferenceStrictRun
 IMCExceptionCursorLedger.
Module IMCExceptionJointSuccessor.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionWriteback.IMCExceptionWriteback.
Import IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.
Import IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Theorem wb_zero choices reset_sample initial whole ex before records :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
    1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before ->
 Store.acc 8009%num (wires ex)=[::true] -> Store.acc 7951%num (wires ex)=[::false] ->
 fault_owner (wires ex) -> is_zero (Store.acc 8256%num (wires ex))=false ->
 0<cycle choices ex ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole ->
 low 39 (Store.acc 46586%num (wires before))=zeros 39 /\ wb_event before=true.
Proof.
 move=>Init Domain Past Link Live Flush Fault Capture Positive Startup.
 have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole ex records Startup Past Positive.
 have Exception:Store.acc 42038%num (wires ex)=[::true].
 { destruct Fault as [[_ Mis]|[_ CSR]];last exact CSR.
   exact(DUTMisalignmentException.DUTMisalignmentException.misalignment_exception (actual choices ex) Mis). }
 have Width:size (Store.acc 7967%num (wires ex))=3.
 { destruct Fault as [[Fu _]|[Fu _]];by rewrite Fu. }
 have FU:Store.acc 7967%num (wires ex)<>from_nat 3 4.
 { destruct Fault as [[Fu _]|[Fu _]];rewrite Fu;discriminate. }
 have Trap:=DUTLiveTrap.DUTLiveTrap.exception_trap (actual choices ex) Live Flush Exception.
 have M:=SupervisorDelegationIMCLegalZero.SupervisorDelegationIMCLegalZero.actual_imc_deleg_s_zero
    choices reset_sample initial whole Init Domain ex records Past.
 have Nonwrite:=DUTSoftwareCSRIMCLegalStrictRun.DUTSoftwareCSRIMCLegalStrictRun.actual_nonwrite
    choices reset_sample initial whole Init Domain ex records Past.
 have Satp:=IMCExceptionTrapSatp.IMCExceptionTrapSatp.satp_clear (actual choices ex) Nonwrite.
 have V:Store.acc 41897%num (wires ex)=zeros 64 :=
    DUTSoftwareCSRIMCLegalStrictRun.DUTSoftwareCSRIMCLegalStrictRun.actual_zero
    choices reset_sample initial whole Init Domain ex records Past DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MTVec.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
 cbn[wires point_of actual] in V,Capture,Width,FU,Satp,Trap,M,Clear |- *.
 split.
 - rewrite (@IMCExceptionTrapRedirect.IMCExceptionTrapRedirect.wb_machine_target choices
   (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1)
   older i0 s0 i1 s1 v0 v1 Capture Width FU Satp Trap M) V.
   reflexivity.
 - have A:=valid_step v0 v1 false.
   have [_ [Same _]]:=control v0.
   cbn[DUTEventValidBindings.DUTEventValidBindings.reg DUTEventValidBindings.DUTEventValidBindings.source] in A.
   change (~~ is_zero (Store.acc 41924%num (ActualRegisterLane.ActualRegisterLane.lane_store v1))=true). by rewrite A Clear Same Trap.
Qed.

(* The two target equalities needed by trap_step_reference now follow
   from the legal-only runs. Neither next PC appears among the premises. *)
Theorem actual_match choices reset_sample initial whole ex before after records
 (expected:bits) (last:option receipt) owner r :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
    1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices before))
    1 [::lo_module_0] 0%num [::] (states choices ex) (inputs choices before) false=Some (states choices before) ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
    1 [::lo_module_0] 0%num [::] (states choices before) (inputs choices after) false=Some (states choices after) ->
 Store.acc 8009%num (wires ex)=[::true] -> Store.acc 7951%num (wires ex)=[::false] ->
 fault_owner (wires ex) -> is_zero (Store.acc 8256%num (wires ex))=false ->
 0<cycle choices ex ->
 retire_owner choices before=Some owner -> actual_receipt choices before owner=Some r ->
 is_zero (Store.acc 9772%num (wires after))=false -> is_zero (Store.acc 14810%num (wires after))=false ->
 reference_match choices after (step choices before after expected last).1.
Proof.
 move=>Init Domain Startup Past ToWB EvalWB ToChecker EvalChecker Live Flush Fault Capture EXPositive
    Retire Receipt Valid RefEvent.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next
    choices initial whole ex before records Past ToWB EvalWB.
 have Checker:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next
    choices initial whole before after _ WB ToChecker EvalChecker.
 have Positive:0<cycle choices after by destruct ToChecker;reflexivity.
 have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
    choices initial whole after _ Startup Checker Positive.
 have [DUT Event]:=wb_zero choices reset_sample initial whole ex before records Init Domain Past ToWB
    Live Flush Fault Capture EXPositive Startup.
 have Ref:=IMCExceptionReferenceStrictRun.IMCExceptionReferenceStrictRun.machine_successor
    choices reset_sample initial whole Init Domain Startup after _ Checker Positive Valid RefEvent.
 apply(trap_step_reference choices before after expected last owner r Clear Event Retire Receipt DUT).
 by rewrite Ref.
Qed.
End IMCExceptionJointSuccessor.
