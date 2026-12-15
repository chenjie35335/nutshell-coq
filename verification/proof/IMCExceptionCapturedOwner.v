From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRExceptionPayloadPorts LoadSynchronizedReceiptExecution IMStartupResetExecutionDomain
 DUTLSUIMCLegalIdleStrictRun BareDTLBIdleFaultIMCLegalStrictRun IMCLegalInterruptPayloadStrictRun
 DUTLSUPFRoute DUTLSUCompleteConsume DUTLSExecMisaligned CSRFunctionalCompletion.
From NutProof Require IMCExceptionFaultOwnerInverse IMCExceptionInactiveVector
 IMCExceptionInactiveLSU IMCExceptionNonCSROwner IMCExceptionWriteback IMCExceptionCursorLedger.
Module IMCExceptionCapturedOwner.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionWriteback.IMCExceptionWriteback.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.

Section Actual.
Context {choices k previous inputs states}
 (view:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states).
Local Notation d := (lane_store view).
Lemma selected :
 Store.acc 42038%num d=[::true] -> is_zero(Store.acc 43251%num d)=false.
Proof.
 move=>Source.
 have [_ Raised]:=node_legacy choices (LoFormalExpr.LoFormalExpr.Cycle k) [::] _ _ 42038%num _
   (view_nodes view 42038%num (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T 43251%num))
    (IMCExceptionFaultOwnerBindings.IMCExceptionFaultOwnerBindings.statement 41 Logic.eq_refl)) Logic.eq_refl.
 change(Store.acc 42038%num d=LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(Store.acc 43251%num d)])in Raised.
 rewrite DUTMisalignmentException.DUTMisalignmentException.fold_or_zero Source in Raised.
 by case:(is_zero(Store.acc 43251%num d)) in Raised |- *.
Qed.

Lemma classify tok origin owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tok origin ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tok=Some owner ->
 Store.acc 44938%num d=zeros 3 ->
 is_zero(Store.acc 1055%num d)=true -> is_zero(Store.acc 1053%num d)=true ->
 Store.acc 42038%num d=[::true] ->
 Store.acc 41543%num d=[::Store.acc 7967%num d == from_nat 3 3] ->
 Store.acc 41573%num d=[::Store.acc 7967%num d == from_nat 3 1] ->
 fault_owner d.
Proof.
 move=>History Slot Idle LoadPF StorePF Raised Port LSU.
 case CSR:(Store.acc 7967%num d == from_nat 3 3).
 - right. exact(conj (elimT eqP CSR) Raised).
 - have Different:Store.acc 7967%num d!=from_nat 3 3 by rewrite CSR.
   have Payload:=IMCExceptionNonCSROwner.IMCExceptionNonCSROwner.same_owner_exception_payload_clear
     choices k states tok origin previous inputs view owner History Slot Different.
   rewrite CSR in Port.
   have Vector:=IMCExceptionInactiveVector.IMCExceptionInactiveVector.inactive_sources
      choices k states previous inputs view
      (CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.actual_sources view Payload) Port.
   rewrite LoadPF StorePF (selected Raised) !andbT in Vector.
   have Mis:=IMCExceptionInactiveLSU.IMCExceptionInactiveLSU.active_fault view (esym Vector).
   left. split;last exact Mis.
   apply/eqP. case Unit:(Store.acc 7967%num d == from_nat 3 1);first reflexivity.
   rewrite Unit in LSU.
   have [NoLoad NoStore]:=IMCExceptionInactiveLSU.IMCExceptionInactiveLSU.inactive view Idle ltac:(by rewrite LSU).
   by rewrite NoLoad NoStore in Vector.
Qed.
Lemma completes :
 Store.acc 44938%num d=zeros 3 -> Store.acc 8009%num d=[::true] ->
 fault_owner d -> is_zero(Store.acc 8256%num d)=false.
Proof.
 move=>Idle Live [[FU Mis]|[FU Raised]].
 - have Done:=DUTLSExecMisaligned.DUTLSExecMisaligned.misalignment_completes view ltac:(tauto).
   have Outer:=DUTLSUCompleteConsume.DUTLSUCompleteConsume.idle_inner_complete view Idle Done.
   by rewrite (DUTLSUCompleteConsume.DUTLSUCompleteConsume.complete_consumes view FU Live Outer).
 - exact(CSRFunctionalCompletion.CSRFunctionalCompletion.csr_fu_completes view FU Live).
Qed.
End Actual.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (reset_sample:seq(VarOrder.T*bits))
 (initial:LoCircuit.LoCircuit.circuit_state) (whole:seq(seq(VarOrder.T*bits))).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.

Lemma ports ex before :
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before ->
 is_zero(Store.acc 42657%num (wires ex))=true -> wb_event before=true ->
 is_zero(Store.acc 1297%num (wires ex))=true /\
 Store.acc 42680%num (wires ex)=[::true] /\ Store.acc 42038%num (wires ex)=[::true] /\
 Store.acc 8009%num (wires ex)=[::true] /\ Store.acc 7951%num (wires ex)=[::false] /\
 Store.acc 41543%num (wires ex)=[::Store.acc 7967%num (wires ex) == from_nat 3 3] /\
 Store.acc 41573%num (wires ex)=[::Store.acc 7967%num (wires ex) == from_nat 3 1].
Proof.
 move=>Link. destruct Link as [k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Actual Prefix History].
 exact(IMCExceptionFaultOwnerInverse.IMCExceptionFaultOwnerInverse.captured_sync v0 v1).
Qed.

(* A synchronous event in the actual WB delay identifies a captured,
   uncancelled owner. No checker outcome or instruction class is assumed. *)
Theorem recovered ex before records :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before ->
 wb_event before=true ->
 0<cycle choices ex /\ Store.acc 8009%num (wires ex)=[::true] /\
 Store.acc 7951%num (wires ex)=[::false] /\ fault_owner (wires ex) /\
 is_zero(Store.acc 8256%num (wires ex))=false.
Proof.
 move=>Run Link WB.
 have IRQ:=IMCLegalInterruptPayloadStrictRun.IMCLegalInterruptPayloadStrictRun.raise_intr_zero
   choices reset_sample initial whole Init Legal ex records Run.
 have [Core [_ [Raised [Live [Flush [Port LSU]]]]]]:=ports ex before Link ltac:(unfold wires;by rewrite IRQ) WB.
 have Positive:0<cycle choices ex.
 { rewrite /wires (IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_core_word
       choices initial whole ex records Startup Run) in Core.
   move: Core. by case: (cycle choices ex). }
 have [events Ledger]:=DUTPMPIMCLegalStrictRun.DUTPMPIMCLegalStrictRun.strict_ledger choices initial whole ex records Run.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices (cycle choices ex)
   (states choices ex) (tokens choices ex) (stores choices ex) events Ledger.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity
   choices (cycle choices ex) (states choices ex) (tokens choices ex)
   (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History)
   _ (view_root (actual choices ex)).
 have [Occupied _]:=Valid.
 rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in Occupied.
 unfold wires in Live. rewrite Live in Occupied.
 case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(tokens choices ex))=>[owner|] in Occupied;last discriminate Occupied.
 have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle
   choices reset_sample initial whole Init Legal ex records Run.
 have [_ [Load StorePF]]:=BareDTLBIdleFaultIMCLegalStrictRun.BareDTLBIdleFaultIMCLegalStrictRun.actual_idle_fault_zero
   choices reset_sample initial whole Init Legal ex records Run.
 have ClearL:is_zero (Store.acc 1055%num (wires ex))=true.
 { rewrite /wires (DUTLSUPFRoute.DUTLSUPFRoute.alias_1055 (actual choices ex))
     (DUTLSUPFRoute.DUTLSUPFRoute.alias_3643 (actual choices ex)) Load. reflexivity. }
 have ClearS:is_zero (Store.acc 1053%num (wires ex))=true.
 { rewrite /wires (DUTLSUPFRoute.DUTLSUPFRoute.alias_1053 (actual choices ex))
     (DUTLSUPFRoute.DUTLSUPFRoute.alias_3642 (actual choices ex)) StorePF. reflexivity. }
 have Fault:=classify (actual choices ex) (tokens choices ex) (stores choices ex) owner
   History Slot Idle ClearL ClearS Raised Port LSU.
 exact(conj Positive (conj Live (conj Flush (conj Fault (completes (actual choices ex) Idle Live Fault))))).
Qed.
End Run.
End IMCExceptionCapturedOwner.
