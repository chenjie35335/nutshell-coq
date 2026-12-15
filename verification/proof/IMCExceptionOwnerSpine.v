From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchRedirectLiveWBOwner WBRedirectCapture DUTTrapRedirect DUTMisalignmentException
 PipelineResetCoherence IMCRedirectActualReceipt FetchResetAliases.
From NutProof Require IMCExceptionFaultOwnerPayload IMCExceptionWriteback IMCExceptionReferenceBankCarry
 IMCExceptionJointTrapStep IMCExceptionJointSuccessor IMCExceptionReferenceOriginRows IMCExceptionTrapCoupled.
Module IMCExceptionOwnerSpine.
Import IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.
Import ActualFlatEdgeView.ActualFlatEdgeView.
Import ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionFaultRowsAddress.IMCExceptionFaultRowsAddress.
Import IMCExceptionReferenceBankCarry.IMCExceptionReferenceBankCarry.
Import IMCExceptionWriteback.IMCExceptionWriteback.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.
Import IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.
Import IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Ltac member := apply FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.pending;
 cbn[FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.statements List.In];tauto.
Ltac field := apply FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.field_type;
 cbn[FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.fields List.In];tauto.

Lemma visible_redirect {choices phase prev i s} (wb:edge_view choices phase prev i s) :
 Store.acc 7915%num (lane_store wb)=[::true] -> Store.acc 7921%num (lane_store wb)=[::true] ->
 Store.acc 46584%num (lane_store wb)=[::true].
Proof.
 move=>Raw Valid.
 have Gate:=EffectiveWriteIntent.EffectiveWriteIntent.band_value wb 8609%num 7915%num 7921%num
   true true ltac:(member) ltac:(field) ltac:(field) Raw Valid.
 rewrite (lane_reference_connection wb 46584%num 1324%num 1 ltac:(member) ltac:(field))
   (lane_reference_connection wb 1324%num 1323%num 1 ltac:(member) ltac:(field))
   (lane_reference_connection wb 1323%num 8159%num 1 ltac:(member) ltac:(field))
   (lane_reference_connection wb 8159%num 8609%num 1 ltac:(member) ltac:(field)) Gate.
 reflexivity.
Qed.

(* Point views are kept independent until their link equalities are
   supplied. This avoids assuming any equality of evaluator proof terms. *)
Theorem owner_effects {choices p0 p1 p2 a0 a1 a2 i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 a0 i0 s0)
 (wb:edge_view choices p1 a1 i1 s1)
 (obs:edge_view choices p2 a2 i2 s2) opcode :
 s0=a1 -> s1=a2 ->
 is_zero (Store.acc 1297%num (lane_store ex))=true ->
 is_zero (Store.acc 1297%num (lane_store wb))=true ->
 is_zero (Store.acc 1297%num (lane_store obs))=true ->
 Store.acc 8009%num (lane_store ex)=[::true] -> Store.acc 7951%num (lane_store ex)=[::false] ->
 fault_owner (lane_store ex) -> is_zero (Store.acc 8256%num (lane_store ex))=false ->
 state_relation (view_state wb) ->
 is_zero (Store.acc (key opcode) (lane_store obs))=false ->
 address_condition opcode (lane_store obs) ->
 Store.acc 46584%num (lane_store wb)=[::true] /\
 Store.acc 9772%num (lane_store obs)=[::true] /\
 Store.acc 8462%num (lane_store obs)=[::true] /\
 state_relation (view_state obs).
Proof.
 move=>Link0 Link1 EXClear WBClear ObsClear Live Flush Fault Capture Bank Active Address.
 subst a1. subst a2.
 have Exception:Store.acc 42038%num (lane_store ex)=[::true].
 { destruct Fault as [[_ Mis]|[_ CSR]];last exact CSR.
   exact(DUTMisalignmentException.DUTMisalignmentException.misalignment_exception ex Mis). }
 have ActiveEX:=active_to_live ex Live Flush.
 have Trap:Store.acc 42680%num (lane_store ex)=[::true].
 { have [_ [_ [Value _]]]:=control ex. by rewrite Value Exception ActiveEX. }
 have Cancel:is_zero (Store.acc 8320%num (lane_store ex))=true by rewrite -(flush_alias ex) Flush.
 have Reset:is_zero (Store.acc 7922%num (lane_store wb))=true
   by rewrite (proj2 (PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal _ _ _ _ _ wb)).
 have [_ [_ [WB [Disabled Commit]]]]:=fault_writeback_commit ex wb obs Live Flush Fault Capture EXClear Cancel Reset.
 have Raw:=WBRedirectCapture.WBRedirectCapture.captured_redirect choices p0 p1 a0 i0 s0 i1 s1 ex wb Capture
   (DUTTrapRedirect.DUTTrapRedirect.trap_redirect ex Trap).
 split;first exact(visible_redirect wb Raw WB).
 split;first exact Commit.
 split.
 - by rewrite (event_valid ex wb obs) EXClear WBClear Trap.
 - exact(carry ex wb obs opcode Bank WBClear ObsClear Disabled Active Address).
Qed.

(* Induction branch for a matched fault. Execution recovers the actual
   receipt. Neither bank equality after the step, PC targets, trigger
   delays, write-mask bits nor a reset of the physical seed is assumed. *)
Theorem matched_step choices input_samples initial reset_sample ex before after records
 (state:coupled choices initial
   (LoRunPrefixSamples.LoRunPrefixSamples.samples input_samples) before) opcode :
 let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples input_samples in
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
 0<cycle choices ex ->
 Store.acc 8009%num (wires ex)=[::true] -> Store.acc 7951%num (wires ex)=[::false] ->
 fault_owner (wires ex) -> is_zero (Store.acc 8256%num (wires ex))=false ->
 is_zero (Store.acc (key opcode) (wires after))=false ->
 event_condition opcode (wires after) ->
 Store.acc 8462%num (wires after)=[::true] /\ Store.acc 9772%num (wires after)=[::true] /\
 exists successor:coupled choices initial whole after,
   let next:=core _ _ _ _ successor in
   IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ next=[::] /\
   IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ next=low 39 (Store.acc 46586%num (wires before)) /\
   IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes (cause_log _ _ _ _ successor)=
   IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes (cause_log _ _ _ _ state).
Proof.
 move=>whole Init Domain Startup Past L0 E0 L1 E1 Positive Live Flush Fault Capture Active Condition.
 pose old:=core _ _ _ _ state.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next
    choices initial whole ex before records Past L0 E0.
 have Obs:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next
    choices initial whole before after _ WB L1 E1.
 have EXClear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
    choices initial whole ex records Startup Past Positive.
 have WBClear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
    choices initial whole before _ Startup WB ltac:(destruct L0;reflexivity).
 have ObsClear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
    choices initial whole after _ Startup Obs ltac:(destruct L1;reflexivity).
 have Bank:=bank _ _ _ _ state WBClear.
 have [Redirect [Commit [DUTEvent RF]]]:=owner_effects
    (actual choices ex) (actual choices before) (actual choices after) opcode
    ltac:(destruct L0;reflexivity) ltac:(destruct L1;reflexivity)
    EXClear WBClear ObsClear Live Flush Fault Capture Bank Active (bank_condition opcode _ Condition).
 have RefEvent:is_zero (Store.acc 14810%num (wires after))=false.
 { have E:=owner_raises (actual choices after) opcode ltac:(by rewrite Commit) Active Condition.
   unfold wires. by rewrite E. }
 have [owner [r [Retire [Receipt _]]]]:=IMCRedirectActualReceipt.IMCRedirectActualReceipt.actual_receipt
    choices input_samples initial before _ WB WBClear Redirect.
 have [_ Delay]:=IMCExceptionJointSuccessor.IMCExceptionJointSuccessor.wb_zero
    choices reset_sample initial whole ex before records Init Domain Past L0 Live Flush Fault Capture Positive Startup.
 have Match:=IMCExceptionJointSuccessor.IMCExceptionJointSuccessor.actual_match
    choices reset_sample initial whole ex before after records
    (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ old)
    (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ old) owner r
    Init Domain Startup Past L0 E0 L1 E1 Live Flush Fault Capture Positive Retire Receipt
    ltac:(unfold wires;by rewrite Commit) RefEvent.
 have FetchClear:is_zero (Store.acc 46594%num (wires before))=true.
 { unfold wires. by rewrite (FetchResetAliases.FetchResetAliases.pc_reset_equal (actual choices before)). }
 have [next [Cells [Empty [Cursor [Expected [Last _]]]]]]:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.trap_redirect
    choices reset_sample initial whole before after _ (origin choices initial whole before) (origin choices initial whole after) old owner r
    Init Domain WB L1 E1 ObsClear FetchClear Redirect Delay Retire Receipt Match.
 have [successor [Core Labels]]:=install choices initial whole before after _ owner r state next
    WB L1 E1 Delay Retire Receipt Redirect Cells Empty Cursor Expected Last RF.
 split;first exact DUTEvent. split;first exact Commit.
 exists successor. cbv zeta. rewrite Core. exact(conj Cells (conj Expected Labels)).
Qed.
End IMCExceptionOwnerSpine.
